import Lax490680Proofs.ProbBase
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Finset
import Mathlib.Algebra.Group.Equiv.Defs

namespace Lax490680Proofs

/-!
## A fixed number of erasures in each list

For a list of length n at rate p use exactly floor(p*n) losses.
The law is a pullback of a fixed template by the uniform shuffle preserving
list names. The same shuffle simultaneously tests all records of a unit.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Shuffles
variable {A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]

/-- Number of losses in a list. -/
def load (name : A → J) (D : Finset A) (j : J) : ℕ := (fibre name j ∩ D).card

/-- A fixed pattern fits within the allowed fraction on each list. -/
def Fits (name : A → J) (q : J → ℝ) (D : Finset A) : Prop :=
  ∀ j, (load name D j : ℝ) ≤ q j * (fibre name j).card

private lemma template_exists (name : A → J) (q : J → ℝ) :
    ∃ D : Finset A, ∀ j, load name D j =
      min (fibre name j).card ⌊q j * (fibre name j).card⌋₊ := by
  let size := fun j => min (fibre name j).card ⌊q j * (fibre name j).card⌋₊
  have pick (j : J) : ∃ U ⊆ fibre name j, U.card = size j :=
    exists_subset_card_eq (min_le_left _ _)
  choose U sub card using pick
  let D := univ.filter fun a => a ∈ U (name a)
  refine ⟨D, ?_⟩
  intro j
  have he : fibre name j ∩ D = U j := by
    ext a
    constructor
    · intro ha
      obtain ⟨hf, hd⟩ := mem_inter.mp ha
      have h := (mem_filter.mp hd).2
      rw [(mem_filter.mp hf).2] at h
      exact h
    · intro ha
      have hf := sub j ha
      exact mem_inter.mpr ⟨hf, mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hf).2]; exact ha⟩⟩
  unfold load
  rw [he]
  exact card j

/-- One deterministic pattern, fixed before shuffling. -/
def template (name : A → J) (q : J → ℝ) : Finset A :=
  Classical.choose (template_exists name q)

lemma load_template (name : A → J) (q : J → ℝ) (j : J) :
    load name (template name q) j = min (fibre name j).card ⌊q j * (fibre name j).card⌋₊ :=
  Classical.choose_spec (template_exists name q) j

lemma template_fits (name : A → J) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) :
    Fits name q (template name q) := by
  intro j
  rw [load_template]
  apply (Nat.cast_le.mpr (min_le_right _ _)).trans
  exact Nat.floor_le (mul_nonneg (hq j) (Nat.cast_nonneg _))

/-- The actual losses under a given shuffle. -/
def sample (name : A → J) (q : J → ℝ) (π : group name) :=
  discard name (template name q) π

omit [DecidableEq J] in
@[simp] theorem mem_discard {name : A → J} {M : Finset A} {π : group name} {a : A} :
    a ∈ discard name M π ↔ π.val a ∈ M :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma load_discard (name : A → J) (M : Finset A) (π : group name) (j : J) :
    load name (discard name M π) j = load name M j := by
  unfold load
  apply le_antisymm
  · apply card_le_card_of_injOn π.val _ π.val.injective.injOn
    intro x hx
    obtain ⟨hs, hd⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (π.property x).trans (mem_filter.mp hs).2⟩,
      mem_discard.mp hd⟩
  · apply card_le_card_of_injOn π.val.symm _ π.val.symm.injective.injOn
    intro x hx
    obtain ⟨hs, hd⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_discard.mpr ?_⟩
    · have h := (π.property (π.val.symm x)).symm
      rw [π.val.apply_symm_apply] at h
      exact h.trans (mem_filter.mp hs).2
    · simpa using hd

private def slice (name : A → J) (M : Finset A) (j : J) : Finset {x // name x = j} :=
  univ.filter fun x => x.val ∈ M

private lemma card_slice (name : A → J) (M : Finset A) (j : J) :
    (slice name M j).card = load name M j := by
  let f : {x // name x = j} ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (slice name M j).map f = fibre name j ∩ M := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, a.property⟩, (mem_filter.mp ha).2⟩
    · intro hx
      obtain ⟨hf, hm⟩ := mem_inter.mp hx
      exact mem_map.mpr ⟨⟨x, (mem_filter.mp hf).2⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
  unfold load
  rw [← he, card_map]

/-- A smaller pattern is contained in the template after one fixed
permutation preserving every list. -/
theorem Fits.embed {name : A → J} {M : Finset A} {q : J → ℝ} (h : Fits name q M) :
    ∃ π : group name, discard name M π ⊆ template name q := by
  let D := template name q
  have pick (j : J) : ∃ t : Equiv.Perm {x // name x = j},
      ∀ a ∈ slice name M j, t a ∈ slice name D j := by
    have le : (slice name M j).card ≤ (slice name D j).card := by
      rw [card_slice, card_slice, load_template]
      exact le_min (card_le_card inter_subset_left) (Nat.le_floor (h j))
    obtain ⟨Y, sub, sz⟩ := exists_subset_card_eq le
    let e : (slice name M j) ≃ Y := Fintype.equivOfCardEq (by simpa using sz.symm)
    exact ⟨e.extendSubtype, fun a ha => sub (e.extendSubtype_mem a ha)⟩
  choose t ht using pick
  let σ := (byList name).symm t
  have map (a : A) (ha : a ∈ M) : σ.val a ∈ D := by
    let b : {x // name x = name a} := ⟨a, rfl⟩
    have hs := ht (name a) b (mem_filter.mpr ⟨mem_univ _, ha⟩)
    exact (mem_filter.mp hs).2
  refine ⟨σ⁻¹, ?_⟩
  intro a ha
  have hm : σ.val.symm a ∈ M := mem_discard.mp ha
  simpa using map _ hm

/-- The entire comparison with fresh losses. Uniform shuffling alone
suffices, without conditioning or a lower tail bound. -/
theorem Fits.compare {name : A → J} {M : Finset A} {q : J → ℝ} (h : Fits name q M)
    (F : Finset A → Prop) (inc : ∀ U V, U ⊆ V → F U → F V) :
    chance (fun π : group name => F (discard name M π)) ≤
      chance (fun π : group name => F (sample name q π)) := by
  obtain ⟨σ, hs⟩ := h.embed
  rw [← perm (Equiv.mulLeft σ)]
  apply mono
  intro π
  apply inc
  intro a ha
  have hx : σ.val (π.val a) ∈ M := (mem_discard (π := σ * π) (a := a)).mp ha
  exact mem_discard.mpr (hs (mem_discard.mpr hx))

end MaximumTransversals.Prob
end
