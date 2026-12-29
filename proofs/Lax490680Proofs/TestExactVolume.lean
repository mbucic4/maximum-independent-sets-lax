/-
All symbols, traces, and auxiliary bits contribute to the table size.
The tape count includes zero directions and all coordinates are tested
together. The cost estimates below bound the full occurrence space,
without merging clauses of equal content.
-/
import Lax490680Proofs.TestExactBoard

namespace Lax490680Proofs

open Finset
open scoped Classical
namespace ShortClauses.ExactLine.Volume
open MaximumTransversals.Scalar.Coset

variable {N x y d g : ℕ}

private def Fits (N x d : ℕ) : Prop := x ≤ N^d

private theorem unit (h : x ≤ N) : Fits N x 1 := by simpa [Fits] using h

private theorem Fits.mul (h : Fits N x d) (k : Fits N y g) :
    Fits N (x*y) (d+g) := by
  unfold Fits
  rw [pow_add]
  exact Nat.mul_le_mul h k

private theorem Fits.add (h : Fits N x d) (k : Fits N y g) (b : 2 ≤ N) :
    Fits N (x+y) (max d g + 1) := by
  unfold Fits
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ b)
  rw [mul_two]
  exact Nat.add_le_add (le_trans h (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    (le_trans k (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

private theorem Fits.pad (h : Fits N x d) (b : 2 ≤ N) (a : d ≤ g) : Fits N x g :=
  le_trans h (Nat.pow_le_pow_right (by omega) a)

variable {F A C J I : Type} [Fintype F] [Fintype A] [Fintype C] [Fintype J] [Fintype I]

private theorem steps (b : 2 ≤ N) (j : Fintype.card J ≤ N) :
    Fits N (Fintype.card (Steps J)) 2 := by
  rw [Fintype.card_fin]
  exact (unit j).add (unit (by omega)) b

private theorem sheet (T : Finset F) (b : 2 ≤ N) (q : Fintype.card F ≤ N)
    (j : Fintype.card J ≤ N) (a : Fits N (Fintype.card A) 3) :
    Fits N (Fintype.card (Sheet J A T)) 11 := by
  have t : Fintype.card T ≤ N := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans q
  let r := unit j
  simp only [Sheet,Fintype.card_sum,Fintype.card_prod]
  exact (r.mul a).add ((a.mul a).mul (r.mul ((unit q).mul (steps b t)))) b

private theorem vault (T : Finset F) (b : 2 ≤ N) (q : Fintype.card F ≤ N)
    (i : Fintype.card (Tr I) ≤ N) (a : Fintype.card A ≤ N) (c : Fintype.card C ≤ N) :
    Fits N (Fintype.card (Vault C I A T)) 14 := by
  have aw := unit a
  have big : Fits N (Fintype.card (Triple A)) 3 := by
    rw [Fintype.card_prod,Fintype.card_prod]
    exact aw.mul (aw.mul aw)
  have one : Fintype.card Unit ≤ N := by simp; omega
  rw [Fintype.card_sum,Fintype.card_prod (α := C),
    Fintype.card_sum (α := Sheet (Tr I) (Triple A) T),
    Fintype.card_prod (α := Triple A) (β := Steps (Tr I))]
  exact (sheet T b q one (aw.pad b (by decide : 1 ≤ 3))).add
    ((unit c).mul ((sheet T b q i big).add (big.mul (steps b i)) b)) b

private theorem tape (a : Fintype.card A ≤ N) : Fits N (Fintype.card (Tape A)) 11 := by
  let aw := unit a
  let big := aw.mul (aw.mul aw)
  simp only [Tape,Triple,Fintype.card_prod]
  exact (aw.mul aw).mul ((big.mul big).mul big)

theorem totals (T : Finset F) (b : 4 ≤ N) (q : Fintype.card F ≤ N)
    (i : Fintype.card (Tr I) ≤ N) (a : Fintype.card A ≤ N) (c : Fintype.card C ≤ N)
    (power : Fintype.card F ^ 39 ≤ N^4) :
    Fintype.card (Vault C I A T × F) + Fintype.card C *
      (Fintype.card (Tape A) * Fintype.card F^39) ≤ N^17 ∧
    Fintype.card (Tape A) * (4 * Fintype.card F^39 + 1) ≤ N^17 := by
  have large : 2 ≤ N := by omega
  have u := unit c
  have t := tape a
  have n : Fits N (Fintype.card F^39) 4 := power
  rw [Fintype.card_prod (α := Vault C I A T)]
  exact ⟨((vault T large q i a c).mul (unit q)).add (u.mul (t.mul n)) large,
    t.mul (((unit b).mul n).add (unit (by omega)) large)⟩

end ShortClauses.ExactLine.Volume
