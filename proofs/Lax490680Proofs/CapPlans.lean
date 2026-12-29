import Lax490680Proofs.CapBase
import Lax490680Proofs.SampleGeo
import Lax490680Proofs.SampleFault

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses
open scoped Classical

variable {C W S K Y D A X : Type}

abbrev Location (C D A Z : Type) := (C × D × A) ⊕ Z

structure Plan (C W D A Z : Type) (V : C → Prop) (s : C → ℕ) (target L price : ℕ) where
  fit : W → Prop
  kept : W → Finset C
  active : W → C → Prop
  marks : C → Location C D A Z → Prop
  portion : W → C → Finset (Location C D A Z)
  use : ∀ w c, active w c → V c ∧ c ∈ kept w
  total : ∀ w, ∑ c ∈ kept w, s c = target
  assign : ∀ w c z, z ∈ portion w c → active w c ∧ marks c z
  small : ∀ w c, (portion w c).card ≤ price
  cover : ∀ w c, c ∉ kept w → ∀ d a, ∃ i, Sum.inl (c,d,a) ∈ portion w i
  sparse : ∀ w, fit w → ∀ c, c ∈ kept w → ∀ d, ∃ M : Finset A, M.card ≤ L ∧
    ∀ i, active w i → ∀ a, marks i (.inl (c,d,a)) → a ∈ M

structure Budget (p a x gap lim price : ℕ) : Prop where
  pos : 0 < gap
  support : 2 * gap * lim < p
  pay : 8 * gap * (x + 4*price) ≤ p*a

def Balanced [Fintype A] (col : A → Y) : Prop :=
  ∀ y, 100*(univ.filter fun a => col a = y).card ≤ Fintype.card A

structure Inner (C W D A : Type) [Fintype D] (V : C → Prop)
    (s L t M price : ℕ) where
  branch : Bool → C → D → Bool
  plain : ∀ b c, ¬V c → ∀ d, branch b c d = false
  plan : ∀ b : Bool, Plan C W D A Empty V
    (fun c => ∑ d, (s - (branch b c d).toNat)) (t-b.toNat) L price
  remove : ∀ b (E : Finset C), E.card ≤ 3*M → ∃ w, (plan b).fit w ∧ ∀ c ∈ E, c ∉ (plan b).kept w

structure Outer (G : Geo S C K Y) (ty : X → Y) (W D A : Type)
    (V : C → Prop) (s : C → ℕ) (target L price h : ℕ)
    extends Plan C W D A (K × X) V s target L price where
  schedule : W → S
  allowed : ∀ w, fit w → ∀ c, c ∈ kept w → G.allowed (schedule w) c
  coverX : ∀ w k x, (¬ ∃ c ∈ kept w, G.lift (schedule w) (ty x) c = k) →
    ∃ i, Sum.inr (k,x) ∈ portion w i
  remove : ∀ z (E : Finset C), E.card ≤ h →
    ∃ w, fit w ∧ schedule w = z ∧ ∀ c ∈ E, c ∉ kept w

end Slots
