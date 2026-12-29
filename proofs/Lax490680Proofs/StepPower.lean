/-
Two elementary ways of spending a small proportional change of
scale. The estimates are written for natural numbers only.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace Lax490680Proofs

namespace Nested.Numbers

variable {a b d n m : ℕ}

theorem close_pow (n : ℕ) (less : b ≤ a) :
    a^(n+1) ≤ b^(n+1) + (n+1)*(a-b)*a^n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have h := Nat.mul_le_mul_right a ih
    rw [add_mul] at h
    have eq : a = b+(a-b) := by omega
    calc
      _ = a^(n+1)*a := pow_succ _ _
      _ ≤ _ := h
      _ = b^(n+2) + (a-b)*b^(n+1) + (n+1)*(a-b)*a^(n+1) := by
        rw [show b^(n+2) = b^(n+1)*b from pow_succ _ _]
        rw [show b^(n+1)*a = b^(n+1)*(b+(a-b)) by rw [←eq]]
        ring
      _ ≤ b^(n+2) + (a-b)*a^(n+1) + (n+1)*(a-b)*a^(n+1) := by gcongr
      _ = _ := by ring

theorem keep_half (len : 2*(n+1)*d ≤ a) :
    a^(n+1) ≤ 2*(a-d)^(n+1) := by
  have h := close_pow n (Nat.sub_le a d)
  have l := Nat.mul_le_mul_left (2*(n+1)) (show a-(a-d) ≤ d by omega)
  have h' := Nat.mul_le_mul_right (a^n) (l.trans len)
  rw [Nat.mul_comm a (a^n),← pow_succ] at h'
  nlinarith only [h,h']

theorem grow_pow (n : ℕ) (less : a ≤ b) :
    a^(n+1) + (n+1)*(b-a)*a^n ≤ b^(n+1) := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have h := Nat.mul_le_mul_right a ih
    have le : a^(n+1) ≤ b^(n+1) := by gcongr
    have p := Nat.mul_le_mul_right (b-a) le
    have e : b^(n+1)*b = b^(n+1)*a + b^(n+1)*(b-a) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le less]
    rw [pow_succ b (n+1),e]
    calc
      _ = (a^(n+1)+(n+1)*(b-a)*a^n)*a + a^(n+1)*(b-a) := by ring
      _ ≤ _ := Nat.add_le_add h p

theorem twice (np : 1 ≤ n) (gap : n*a+a ≤ n*b) :
    2*a^n ≤ b^n := by
  have less : a ≤ b := by nlinarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have size : a ≤ (k+1)*(b-a) := by
    rw [Nat.mul_sub]
    change (k+1)*a+a ≤ (k+1)*b at gap
    omega
  have add := Nat.mul_le_mul_right (a^k) size
  rw [Nat.mul_comm a (a^k),← pow_succ] at add
  exact (by rw [two_mul]; exact Nat.add_le_add_left add _ : 2*a^(k+1) ≤
    a^(k+1) + (k+1)*(b-a)*a^k).trans (grow_pow k less)

theorem power16 (n : ℕ) (pos : 256 ≤ n) : n^16 ≤ (2:ℕ)^n := by
  induction n,pos using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have q := keep_half (a := n+1) (n := 15) (d := 1) (by omega)
    rw [Nat.add_sub_cancel] at q
    exact q.trans ((Nat.mul_le_mul_left _ ih).trans_eq (by rw [pow_succ,Nat.mul_comm]))

end Nested.Numbers
