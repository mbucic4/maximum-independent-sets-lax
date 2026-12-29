/-
Low-intersection sets with a 16K-letter alphabet. The sharper count
of r-subsets permits exponentially many schedules while keeping the
physical point space small. All inequalities are integer inequalities.
-/
import Lax490680Proofs.BinSets
import Lax490680Proofs.TrialCount

import Lax490680.Intersections

namespace Lax490680Proofs

open Finset
namespace Nested.BinPacking
open MaximumTransversals.BinSets MaximumTransversals.Trials.Count

variable {l r K m : ℕ}

private theorem choose (hr : 0 < r) (hl : l = r*K) :
    l.choose r ≤ (8*K)^r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r^r by positivity)
  apply (choose_bound l r).trans
  rw [← mul_pow,hl]
  exact le_of_eq (by ring)

/-- A fixed word forbids at most a fraction 2^(-r) of the candidates. -/
theorem exclusion (hr : 0 < r) (hl : l = r*K) (w : Word l (16*K)) :
    (close w r).card ≤ (8*K)^r * (16*K)^(l-r) := by
  let M := powersetCard r (univ : Finset (Fin l))
  have sub : close w r ⊆ M.biUnion (equalOn w) := by
    intro v hv
    obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
      mem_filter.mpr ⟨mem_univ _,fun _ hi => (mem_filter.mp (hA hi)).2⟩⟩
  have count : M.card ≤ (8*K)^r := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact choose hr hl
  calc
    _ ≤ ∑ A ∈ M, (equalOn w A).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _A ∈ M, (16*K)^(l-r) := by
      apply sum_le_sum
      intro A hA
      exact (fixed_card w A).trans (by rw [(mem_powersetCard.mp hA).2])
    _ = M.card * (16*K)^(l-r) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ count

private theorem words (hk : 0 < K) (hr : 0 < r) (hl : l = r*K) (many : m ≤ 2^r) :
    ∃ C : Finset (Word l (16*K)), C.card = m ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (eqs a b).card < r := by
  have le : r ≤ l := by rw [hl]; exact Nat.le_mul_of_pos_right _ hk
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨C,count,ok⟩ := ih (by omega)
    have room : (C.biUnion (fun a => close a r)).card <
        (univ : Finset (Word l (16*K))).card := by
      apply lt_of_le_of_lt card_biUnion_le
      calc
        _ ≤ ∑ _a ∈ C, (8*K)^r * (16*K)^(l-r) :=
          sum_le_sum fun a _ => exclusion hr hl a
        _ = m * ((8*K)^r * (16*K)^(l-r)) := by rw [sum_const,Nat.nsmul_eq_mul,count]
        _ < 2^r * ((8*K)^r * (16*K)^(l-r)) := Nat.mul_lt_mul_of_pos_right many (by positivity)
        _ = (16*K)^l := by
          rw [← mul_assoc,← mul_pow,show 2*(8*K) = 16*K by ring,
            ← pow_add,Nat.add_sub_of_le le]
        _ = _ := by simp [Word]
    obtain ⟨w,_,free⟩ := exists_mem_notMem_of_card_lt_card room
    have far (a : Word l (16*K)) (ha : a ∈ C) : (eqs a w).card < r := by
      by_contra! h
      exact free (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have fresh : w ∉ C := by
      intro hw
      have h := far _ hw
      simp [eqs] at h
      omega
    refine ⟨insert w C,by rw [card_insert_of_notMem fresh,count],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · exact (ne rfl).elim
    · rw [show eqs a b = eqs b a from by simp [eqs,eq_comm]]
      exact far _ v
    · exact far _ u
    · exact ok _ u _ v ne

/--
---
conclusion: Lax490680.Intersections.sets
---
After choosing a word, exclude those agreeing with it in at least $r$
positions. A union bound over the sets of $r$ positions leaves a new
word at each step.
-/
theorem sets (hk : 0 < K) (hr : 0 < r) (hl : l = r*K) (many : m ≤ 2^r) :
    ∃ T : Fin m → Finset (Fin l × Fin (16*K)), (∀ i, (T i).card = l) ∧
      ∀ i j, i ≠ j → (T i ∩ T j).card * K < l := by
  obtain ⟨C,count,ok⟩ := words hk hr hl many
  let e : Fin m ≃ C := (Fintype.equivFinOfCardEq (by simpa using count)).symm
  refine ⟨fun i => graph (e i).val,?_,?_⟩
  · intro i
    change (graph (e i).val).card = l
    rw [graph,card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
      card_univ,Fintype.card_fin]
  · intro i j ne
    have sep := ok _ (e i).property _ (e j).property
      (fun he => ne (e.injective (Subtype.ext he)))
    have sm := lt_of_le_of_lt (graph_small _ _) sep
    exact (Nat.mul_lt_mul_of_pos_right sm hk).trans_eq hl.symm

end Nested.BinPacking
