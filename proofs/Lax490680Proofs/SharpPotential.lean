/-
An explicit integer-valued loss for the survival exponent. The middle
term is an integer ceiling of a root, defined directly by its power
inequality. No real logarithms or fractional powers enter the recurrence.
-/
import Lax490680Proofs.SlotScale
import Mathlib.Data.Nat.Find

namespace Lax490680Proofs

namespace Nested.Numbers

variable {D E v y z : ℕ}

private theorem root_exists (E v y : ℕ) :
    ∃ n : ℕ, y^E * v^10 ≤ n^(E+1) := by
  let n := y^E * v^10 + 1
  have pos : 1 ≤ n := Nat.succ_pos _
  refine ⟨n,(Nat.le_succ _).trans ?_⟩
  simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ E+1 by omega)

/-- Ceiling of the (E+1)-st root of y^E v^10. -/
noncomputable def debt (E v y : ℕ) : ℕ := Nat.find (root_exists E v y)

theorem debt_spec (E v y : ℕ) : y^E * v^10 ≤ (debt E v y)^(E+1) :=
  Nat.find_spec (root_exists E v y)

theorem debt_le (h : y^E * v^10 ≤ z^(E+1)) : debt E v y ≤ z :=
  Nat.find_min' (root_exists E v y) h

theorem le_debt (hy : z ≤ y) (hv : z ≤ v^10) : z ≤ debt E v y := by
  have hz : z^(E+1) ≤ (debt E v y)^(E+1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hy _) hv).trans (debt_spec E v y)
  by_contra! h
  exact (Nat.pow_lt_pow_left h (Nat.succ_ne_zero E)).not_ge hz

/-- The first cap guarantees an exponent of at least 2^v even at a
terminal step. The second keeps the initial loss independent of k. -/
noncomputable def loss (D E v y : ℕ) : ℕ :=
  min (y-v) (min (debt E v y) (v^(D+16)))

theorem loss_bounds (hv : 100 ≤ v) (height : v^8 ≤ y) :
    4000*v^2 ≤ loss D E v y ∧ loss D E v y + v ≤ y ∧ loss D E v y ≤ v^(D+16) := by
  have v4 : 4000*v^2+v ≤ v^4 := by
    have big : 4001 ≤ v^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (v^2) big]
  have wide : 4000*v^2+v ≤ v^8 :=
    v4.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have floor := wide.trans height
  unfold loss
  refine ⟨le_min (by omega) (le_min (le_debt (by omega) ?_) ?_),
    by omega,(min_le_right _ _).trans (min_le_right _ _)⟩
  · exact (show 4000*v^2 ≤ v^8 by omega).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  · exact (show 4000*v^2 ≤ v^8 by omega).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

theorem loss_stop (hv : 100 ≤ v) (height : v^8 ≤ y) (stop : y ≤ v^10) :
    loss D E v y + v = y := by
  have high : v ≤ y := (show v ≤ v^8 by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < v by omega)
      (show 1 ≤ 8 by decide)).trans height
  have a : y ≤ debt E v y := le_debt le_rfl stop
  have b : y ≤ v^(D+16) := stop.trans (Nat.pow_le_pow_right (by omega) (by omega))
  unfold loss
  omega

end Nested.Numbers
