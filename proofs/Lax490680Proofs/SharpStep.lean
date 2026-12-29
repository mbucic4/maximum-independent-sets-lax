import Lax490680Proofs.SharpGap
import Lax490680Proofs.SharpSwitch
import Lax490680Proofs.CapGraph

namespace Lax490680Proofs

/-! The descending step, given the deterministic layer implication. -/

open MaximumTransversals.Shuffles MaximumTransversals.Prob
open Finset
open scoped Classical
noncomputable section
namespace Slots

variable {S C K Y W U D A P X : Type}
    [Fintype S] [Fintype C] [Fintype K] [Fintype Y] [Fintype U]
    [Fintype D] [Fintype A] [Fintype P] [Fintype X]
    [DecidableEq P] [DecidableEq X] [DecidableEq Y]
    {G : Geo S C K Y} {V : C → Prop} {g : U → Prop} {ty : X → Y}
    {col : A → Y} {tag' : Gate g D A → Y}
    {s : C → ℕ} {t price L a b B v₀ i v w y y' Z Z' τ : ℕ}
    {bad : Finset A → Prop}

local notation "A₁" => Growth g D A
local notation "col₁" => Sum.elim (col ∘ Prod.snd : Latent g D × A → Y) tag'
local notation "M₁" => 2^(8*v-3)
local notation "X₁" => Output V P A₁ (K × X)
local notation "ty₁" => shade V P col₁ (ty ∘ Prod.snd : K × X → Y)
local notation "X₀" => ((Latent V P × Gate g D A) ⊕ X₁)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
theorem Outer.simultaneous (O : Outer G ty W P A₁ V s t M₁ price (2^(τ-1000*v^2)))
    (F : ∀ c, Frame A₁ Y P X col₁ ty b M₁ (s c))
    (R : Frame A Y (Latent g D) (Gate g D A) col tag' a L b)
    (law : Law bad B v₀ v)
    (hv : 256 ≤ v) (hb : 1 ≤ B) (small : B ≤ v)
    (units : Fintype.card U = 2^(16*v)) (copies : Fintype.card D = Fintype.card U ^ B)
    (grow : v ≤ w) (slow : w ≤ v^2) (wide : 1000*B*w ≤ v^2)
    (start : v₀ ≤ v) (index : i ≤ v)
    (height : v^8 ≤ y) (child : y-τ ≤ y') (lo : 2000*v^2 ≤ τ) (hi : τ ≤ y/10)
    (reserve : 4000*v^2 ≤ Z) (jump : Z'+2000*v^2 ≤ Z+τ/v^4)
    (teams : Fintype.card C = 2^τ) (plays : Fintype.card S = 2^(τ/v^4))
    (ranks : Fintype.card K = 2^(τ+2*(4000*(B+1)*v)))
    (big : 2^22*(B+1) ≤ v) (colors : Fintype.card Y ≤ 2^(v/10))
    (len : ListSize w y' P ty) (thin : O.thin (2^((200*B+4)*v)))
    (clip : Z'+w ≤ y') (next : 1000000*(B+1)*v ≤ w)
    (menu : O.menu (2^((200*B+101)*v)))
    (prior : ∀ c, (F c).Low B v₀ (i+1) w y' Z')
    (inner : ∀ E, ¬exposed g D M₁ bad E → R.reserves E M₁)
    (build : ∀ π : S → C → group (tag (P := P) ty),
      ∃ H : Frame A₁ Y (Latent V P) X₁ col₁ ty₁ b (2*M₁) t,
        ∀ E w, O.fit w → (∀ c ∈ O.kept w, (F c).success (discard (tag ty)
          (presented O (promotedLoss V (faulty g D M₁ bad) E) w c)
          (π (O.schedule w) c))) → H.success E) :
    ∃ H : Frame A Y (Latent V P × Latent g D) X₀ col (Sum.elim (tag' ∘ Prod.snd) ty₁) a L t,
      H.Low B v₀ i v y Z := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by rw [teams]; positivity)
  have hn := t_range (2*B) v₀ i
  have stable : Stable (exposed g D M₁ bad) (p B v) (exRate B v₀ i) (risk (testCost v)) :=
    law.expose (i := i) g D hv hb units copies
  have stock : Reliable (faulty g D M₁ bad) (exRate B v₀ i) (risk (testCost v)) :=
    rising g D _ (Reliable.relax law hn.2.1 le_rfl) (risk_pos _).le
      (growth_risk hv hb units copies)
  let tint : X₀ → Y := Sum.elim (tag' ∘ Prod.snd) ty₁
  let E := fun (losses : Finset ((Latent V P × Latent g D) ⊕ X₀)) => promotedLoss V (faulty g D M₁ bad)
    (Frame.above losses (exposed g D M₁ bad))
  let damage := sample (tag (P := Latent V P × Latent g D) tint)
    (rates (p B v) (exRate B v₀ i))
  have mixed : Mixed damage (E ∘ damage) (4 * risk (testCost v)) (exRate B v₀ i) := by
    have m : Mixed damage damage (p B v) (exRate B v₀ i) :=
      sample_mixed _ (risk_pos _).le hn.1
    exact (m.above stable).promote stock (risk_pos _).le
  obtain ⟨prob,gap⟩ := Together.price_gap hv small slow wide
  have gap' := Together.vertex_gap hv start grow index wide
  have enough := Together.enough_slots hv height child lo hi reserve jump teams plays ranks big colors
  choose H useH using build
  let G' := fun π => (H π).openSlots R
  have previous (c : C) : Low ty (F c).success (p B w) (exRate B v₀ (i+1)) (score y' Z') :=
    Frame.low_iff.mp (prior c)
  obtain ⟨π,success⟩ := Together.switch O tint (fun c => (F c).success) (fun π => (G' π).success)
    E (fun c _ _ le => (F c).success_mono le) previous mixed ⟨hn.1,hn.2.2⟩
    ⟨mul_nonneg (by norm_num) (risk_pos _).le,prob⟩ gap gap' enough menu
    (Together.menu_cost hv next clip) (by positivity) thin
    (Together.enough_length hb wide len) (by
      intro π D' r fit ok
      exact Frame.openSlots_success (H π) R D' _ (fun _ => inner _) (useH π _ r fit ok))
  exact ⟨G' π,inferInstance,inferInstance,inferInstance,success⟩

end Slots
end
