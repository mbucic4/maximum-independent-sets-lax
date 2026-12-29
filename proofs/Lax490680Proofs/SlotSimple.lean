/-
Explicit dyadic bounds for the rising allocation.
No growth rates or hidden rounding assumptions enter this step.
-/
import Lax490680Proofs.SlotQuotas
import Lax490680Proofs.TestExactRecord
import Lax490680Proofs.StepPower
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr

namespace Lax490680Proofs

namespace Nested.Numbers

theorem mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) h
theorem strict {a b : ℕ} (h : a < b) : 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide) h

theorem plus (a b : ℕ) {c : ℕ} (ha : a ≤ 2^c) (hb : b ≤ 2^c) :
    a + b ≤ 2^(c+1) := by
  rw [pow_succ]
  omega

theorem scale16 (v : ℕ) (large : 20 ≤ v) : 16*v ≤ 2^v := by
  induction v,large using Nat.le_induction with
  | base => decide
  | succ v h ih => rw [pow_succ]; omega

end Nested.Numbers
