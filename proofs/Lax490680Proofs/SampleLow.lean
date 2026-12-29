import Lax490680Proofs.CapBase
import Lax490680Proofs.ProbScales
import Mathlib.Data.Fintype.Sum

namespace Lax490680Proofs

/-!
## Fixed-list erasures for abstract slots

Erase whole permanent slots at the current block rate. Exterior
erasures act on individual vertices, once for each physical label.
-/

open MaximumTransversals.Prob MaximumTransversals.Shuffles Finset
open scoped Classical
noncomputable section
namespace Slots

variable {A P X Y : Type} {col : A → Y} {ty : X → Y} {s L k : ℕ}

def tag (ty : X → Y) : P ⊕ X → Option Y
  | .inl _ => none
  | .inr x => some (ty x)

theorem split_shuffle {S C : Type} (π : S → C → group (tag (P := P) ty)) :
    ∃ (f : S → C → Equiv.Perm P) (g : S → C → Equiv.Perm X),
      (∀ s c p, (π s c).val (.inl p) = .inl (f s c p)) ∧
      (∀ s c x, (π s c).val (.inr x) = .inr (g s c x)) ∧
      ∀ s c x, ty (g s c x) = ty x := by
  have first (s) (c) (p) : ∃ q, (π s c).val (.inl p) = .inl q := by
    have eq := (π s c).property (.inl p)
    cases h : (π s c).val (.inl p) with
    | inl q => exact ⟨q,rfl⟩
    | inr x => rw [h] at eq; contradiction
  have second (s) (c) (x) : ∃ y, (π s c).val (.inr x) = .inr y := by
    have eq := (π s c).property (.inr x)
    cases h : (π s c).val (.inr x) with
    | inl q => rw [h] at eq; contradiction
    | inr y => exact ⟨y,rfl⟩
  choose core h using first
  choose ext m using second
  have ci : ∀ s c, Function.Bijective (core s c) := by
    intro s c
    constructor
    · intro p q eq
      exact Sum.inl.inj ((π s c).val.injective (by rw [h,h,eq]))
    · intro p
      obtain ⟨(q|x),e⟩ := (π s c).val.surjective (.inl p)
      · rw [h] at e
        exact ⟨q,Sum.inl.inj e⟩
      · rw [m] at e; contradiction
  have xi : ∀ s c, Function.Bijective (ext s c) := by
    intro s c
    constructor
    · intro x y eq
      exact Sum.inr.inj ((π s c).val.injective (by rw [m,m,eq]))
    · intro x
      obtain ⟨(p|y),e⟩ := (π s c).val.surjective (.inr x)
      · rw [h] at e; contradiction
      · rw [m] at e
        exact ⟨y,Sum.inr.inj e⟩
  refine ⟨fun s c => Equiv.ofBijective _ (ci s c),fun s c => Equiv.ofBijective _ (xi s c),h,m,?_⟩
  · intro s c x
    have eq := (π s c).property (.inr x)
    rw [m] at eq
    exact Option.some.inj eq

def ListSize (v y : ℕ) (P : Type) {X Y : Type}
    [Fintype P] [Fintype X] [DecidableEq Y] (ty : X → Y) : Prop :=
  ∀ j, 2^(y-4*v) ≤ (fibre (tag (P := P) ty) j).card

def exRate (B v₀ i : ℕ) : ℝ := t (2*B) v₀ i

def slotRatio (B v₀ : ℕ) : ℝ := ratio (2*B) v₀

def rates (p t : ℝ) : Option Y → ℝ
  | none => p
  | some _ => t

def Low [Fintype (P ⊕ X)] [DecidableEq (P ⊕ X)] [DecidableEq Y]
    (ty : X → Y) (pass : Finset (P ⊕ X) → Prop) (p t : ℝ) (e : ℕ) : Prop :=
  chance (fun π => ¬pass (sample (tag ty) (rates p t) π)) ≤ risk e

variable [Fintype A] [Fintype P]

def Frame.Low (F : Frame A Y P X col ty s L k) (B v₀ i v y Z : ℕ) : Prop :=
  ∃ (r : Fintype (P ⊕ X)) (d : DecidableEq (P ⊕ X)) (e : DecidableEq Y),
    @Slots.Low P X Y r d e ty F.success
      (p B v) (exRate B v₀ i) (score y Z)

theorem Frame.low_iff {d : DecidableEq (P ⊕ X)} {e : DecidableEq Y}
    {r : Fintype (P ⊕ X)} {F : Frame A Y P X col ty s L k} {B v₀ i v y Z : ℕ} :
    F.Low B v₀ i v y Z ↔
      @Slots.Low P X Y r d e ty F.success
        (p B v) (exRate B v₀ i) (score y Z) := by
  constructor
  · rintro ⟨r₀,d₀,e₀,h⟩
    cases Subsingleton.elim r₀ r
    cases Subsingleton.elim d₀ d
    cases Subsingleton.elim e₀ e
    exact h
  · exact fun h => ⟨r,d,e,h⟩

end Slots
end
