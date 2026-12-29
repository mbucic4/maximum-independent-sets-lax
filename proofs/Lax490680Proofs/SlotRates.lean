/-
Variable reciprocal gaps. A test on t = 2^τ units may use
(144τ+2)^451. At a rising step the available stock pays a polynomial
in the current scale. On the way down the next scale pays for the
logarithm of τ, including when τ is exponentially large.
-/
import Lax490680Proofs.SlotSimple
import Lax490680Proofs.StepPower

namespace Lax490680Proofs

namespace Nested.Numbers

set_option exponentiation.threshold 2048

variable {v w m τ e n : ℕ}

def toll (τ : ℕ) := (144*τ+2)^451

theorem toll_pos (τ : ℕ) : 0 < toll τ :=
  Nat.pow_pos (Nat.add_pos_right _ (by decide))

theorem test_at (h : n ≤ (2^τ)^6) (he : 69360 ≤ e) :
    ShortClauses.AtSize n (toll τ) e :=
  ShortClauses.record_dyadic h le_rfl he

theorem fall_price (depth : τ ≤ 2^(m+2)) (low : 100 ≤ m) (growth : 10000*m ≤ w) :
    32*toll τ ≤ 2^(w/16) := by
  have b : 144*τ + 2 ≤ 2^(m+2+8) := by
    have := Nat.one_le_pow (m+2) 2 (by decide)
    rw [pow_add _ (m+2)]
    omega
  calc
    _ ≤ 2^5 * (2^(m+2+8))^451 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 451)
    _ = 2^(5+(m+2+8)*451) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := mono (by omega)

theorem bigpower (high : 10000000 ≤ v) : v^2048 ≤ 2^v := by
  let a := v/256
  have lower : 256 ≤ a := by omega
  have square : v ≤ a^2 := by
    have := Nat.mul_le_mul_left a (show 512 ≤ a by omega)
    rw [sq]
    omega
  calc
    _ ≤ (a^2)^2048 := Nat.pow_le_pow_left square _
    _ = (a^16)^256 := by rw [← pow_mul,← pow_mul]
    _ ≤ (2^a)^256 := Nat.pow_le_pow_left (power16 _ lower) _
    _ ≤ _ := by rw [← pow_mul]; exact mono (Nat.div_mul_le_self v 256)

theorem rise_price (high : 10000000 ≤ v) (next : w ≤ v^2) :
    32*toll (16*w) ≤ 2^v := by
  have b : 144*(16*w)+2 ≤ v^3 := by
    have := Nat.mul_le_mul_left (v^2) (show 3000 ≤ v by omega)
    have := Nat.one_le_pow 2 v (by omega)
    rw [pow_succ]
    omega
  calc
    _ ≤ v * (v^3)^451 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left b _)
    _ ≤ v^2048 := by
      rw [← pow_mul,← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := bigpower high

end Nested.Numbers
