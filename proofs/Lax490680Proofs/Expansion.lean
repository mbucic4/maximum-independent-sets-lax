/-
Existence of a family of incidences satisfying many expansion
conditions at once. A choice is a function from the incidence slots
I to the ordinary indices R. The input inequality is a finite sum,
estimated in the proof of the mask lemma.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.Expansion
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]

/- Pick one occurrence of each value. When a collision bound fails,
there are j slots T disjoint from all the picked occurrences. -/
omit [Fintype I] [Fintype R] in
lemma repeated (A : Finset I) (f : I → R) (j : ℕ)
    (many : (A.image f).card + j ≤ A.card) :
    ∃ T ∈ A.powersetCard j, ∀ i ∈ T, ∃ u ∈ A \ T, f u = f i := by
  let W := A.image f
  have rep (v : W) : ∃ u ∈ A, f u = v.val := mem_image.mp v.property
  choose pick pin eq using rep
  let D := W.attach.image pick
  have small : D.card ≤ W.card := (card_image_le).trans card_attach.le
  have cover : j ≤ (A \ D).card := by
    have := card_sdiff_add_card_inter A D
    have h : (A ∩ D).card ≤ D.card := card_le_card inter_subset_right
    change W.card + j ≤ A.card at many
    omega
  obtain ⟨T,ts,n⟩ := exists_subset_card_eq cover
  refine ⟨T,mem_powersetCard.mpr ⟨ts.trans sdiff_subset,n⟩,?_⟩
  intro i hi
  let v : W := ⟨f i,mem_image_of_mem f (mem_sdiff.mp (ts hi)).1⟩
  have h : pick v ∈ D := mem_image.mpr ⟨v,mem_attach _ _,rfl⟩
  exact ⟨pick v,mem_sdiff.mpr ⟨pin v,fun hx => (mem_sdiff.mp (ts hx)).2 h⟩,eq v⟩

def group (R : Type) [Fintype R] [DecidableEq R] (A T : Finset I) :
    Finset (I → R) :=
  univ.filter (fun f => ∀ i ∈ T, ∃ u ∈ A \ T, f u = f i)

/- Keep all values outside T, and encode each slot in T by a pointer
to a matching slot in A outside T. -/
lemma encode (A T : Finset I) :
    (group R A T).card ≤ (Fintype.card R)^(Fintype.card I-T.card) * A.card^T.card := by
  classical
  let H := group R A T
  have choosePtr (w : H) (i : T) : ∃ u : A, u.val ∉ T ∧ w.val u.val = w.val i.val := by
    obtain ⟨u,hu,eq⟩ := (mem_filter.mp w.property).2 i.val i.property
    exact ⟨⟨u,(mem_sdiff.mp hu).1⟩,(mem_sdiff.mp hu).2,eq⟩
  choose ptr away eq using choosePtr
  let outside := Tᶜ
  let code (w : H) : (↑outside → R) × (↑T → ↑A) :=
    (fun i => w.val i.val,ptr w)
  have inj : Function.Injective code := by
    intro w z same
    have off (i : I) (h : i ∉ T) : w.val i = z.val i :=
      congrFun (congrArg Prod.fst same) ⟨i,mem_compl.mpr h⟩
    have keys (i : T) : ptr w i = ptr z i := congrFun (congrArg Prod.snd same) i
    apply Subtype.ext
    funext i
    by_cases h : i ∈ T
    · let j : T := ⟨i,h⟩
      change w.val j.val = z.val j.val
      rw [←eq w j,←eq z j,off _ (away w j),keys j]
    · exact off i h
  have sz := Fintype.card_le_of_injective code inj
  simpa [H,outside,Fintype.card_prod,card_compl] using sz

def bad (R : Type) [Fintype R] [DecidableEq R] (A : Finset I) (j : ℕ) : Finset (I → R) :=
  univ.filter (fun f => (A.image f).card + j < A.card)

theorem one_condition (A : Finset I) (j : ℕ) :
    (bad R A j).card ≤ A.card.choose j *
      ((Fintype.card R)^(Fintype.card I-j) * A.card^j) := by
  have sub : bad R A j ⊆ (A.powersetCard j).biUnion (group R A) := by
    intro f hf
    obtain ⟨T,ht,tg⟩ := repeated A f j (mem_filter.mp hf).2.le
    exact mem_biUnion.mpr ⟨T,ht,mem_filter.mpr ⟨mem_univ _,tg⟩⟩
  apply le_trans ((card_le_card sub).trans card_biUnion_le)
  calc
    _ ≤ ∑ _T ∈ A.powersetCard j,
        (Fintype.card R)^(Fintype.card I-j) * A.card^j := by
      apply sum_le_sum
      intro T ht
      simpa only [(mem_powersetCard.mp ht).2] using encode (R := R) A T
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_powersetCard]

/-- Joint choice. For every condition z, A z is the set of slots in that
condition. Its |A z| values may lose at most j z distinct neighbours. -/
theorem exists_expanding {Z : Type} (tests : Finset Z)
    (A : Z → Finset I) (j : Z → ℕ)
    (count : (∑ z ∈ tests, (A z).card.choose (j z) *
        ((Fintype.card R)^(Fintype.card I-j z) * (A z).card^(j z))) <
      (Fintype.card R)^(Fintype.card I)) :
    ∃ f : I → R, ∀ z ∈ tests, (A z).card ≤ ((A z).image f).card + j z := by
  classical
  have few : (tests.biUnion (fun z => bad R (A z) (j z))).card <
      (univ : Finset (I → R)).card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans
      (sum_le_sum (fun z _ => one_condition (R := R) (A z) (j z)))) ?_
    simpa using count
  obtain ⟨f,_,good⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨f,?_⟩
  intro z hz
  by_contra! h
  exact good (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end MaximumTransversals.Expansion
