/-
Estimate the number of copies needed to pay for the initial test.
-/
import Lax490680Proofs.SharpInduction
import Lax490680Proofs.SharpBoot

namespace Lax490680Proofs

open Finset MaximumTransversals
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers

theorem initial_cost {d : ℕ} (size : 10000000000000 ≤ d) :
    10000000*(1000*d)^2 ≤ (2:ℕ)^d := by
  calc
    _ = 10000000000000*d^2 := by ring
    _ ≤ d*d^2 := Nat.mul_le_mul_right _ size
    _ ≤ d^16 := by
      rw [Nat.mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := power16 d (by omega)

end Slots
end
