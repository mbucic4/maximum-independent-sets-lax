/-
A finite integer estimate for the global incidence union bound.
It applies to the larger cell count N ≤ y^256 in the passage proof.
Cancel the m in the number of m-sets against m of the repeated slots.
This avoids logarithms and bounds on the base of natural logarithms.
-/
import Lax490680Proofs.Expansion
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lax490680Proofs

namespace MaximumTransversals.Trials.Count

/-- A coarse factorial estimate by cutting the product in half. -/
lemma factorial (k : ℕ) : k^k ≤ 8^k * k.factorial := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 2
    · rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> decide
    let a := (k+1)/2
    have low : k ≤ 2*a := by unfold a; omega
    have lt : a < k := by unfold a; omega
    have hi : k+3*a ≤ 3*k := by unfold a; omega
    have fact : a.factorial * a^(k-a) ≤ k.factorial := by
      have h : a^(k-a) ≤ k.descFactorial (k-a) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial _ _)
      have eq := Nat.factorial_mul_descFactorial (Nat.sub_le k a)
      rw [show k-(k-a)=a by omega] at eq
      exact (Nat.mul_le_mul_left _ h).trans_eq eq
    have two : 2^k * 8^a ≤ (8:ℕ)^k := by
      rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hi
    calc
      _ ≤ (2*a)^k := Nat.pow_le_pow_left low _
      _ = 2^k * (a^a * a^(k-a)) := by rw [mul_pow,← pow_add,Nat.add_sub_of_le lt.le]
      _ ≤ 2^k * ((8^a * a.factorial) * a^(k-a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (ih a lt))
      _ = (2^k * 8^a) * (a.factorial * a^(k-a)) := by ring
      _ ≤ _ := Nat.mul_le_mul two fact

lemma choose_bound (n k : ℕ) : n.choose k * k^k ≤ (8*n)^k := by
  calc
    _ ≤ n.choose k * (8^k * k.factorial) := Nat.mul_le_mul_left _ (factorial k)
    _ = 8^k * (k.factorial * n.choose k) := by ring
    _ ≤ _ := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

lemma choose_slots {v j z : ℕ} (pos : 0 < j) (eq : v = 4*z*j) :
    v.choose j ≤ (32*z)^j := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < j^j by positivity)
  apply (choose_bound v j).trans
  rw [← mul_pow,eq]
  exact le_of_eq (by ring)

end MaximumTransversals.Trials.Count
