import Lax490680Proofs.ProbNumbers
import Lax490680Proofs.ProbFault

namespace Lax490680Proofs

/-!
## Exact integer exponents for one recursive call

The recursion needs a quadratic reserve to pay for naming units even
when the exponential part of the current score is small. A single
transition pays separately for spoils and for all records failing.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

variable {v v' y y' u τ Z Z' μ B v₀ i : ℕ}

private theorem big_pow {n : ℕ} (h : 256 ≤ n) : n^20 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have step := Nat.pow_le_pow_left (show 64*(n+1) ≤ 65*n by omega) 20
    rw [mul_pow, mul_pow] at step
    have le : (n+1)^20 ≤ 2*n^20 := by omega
    rw [pow_succ (2:ℕ) n]
    omega

private theorem reserve {n : ℕ} (hn : 256 ≤ n) (hy : y ≤ 2*n) : y^2 ≤ 2^n := by
  calc
    _ ≤ (2*n)^2 := Nat.pow_le_pow_left hy _
    _ = 4*n^2 := by ring
    _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n^4 := by ring
    _ ≤ n^20 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := big_pow hn

private theorem long (hv : 256 ≤ v) (hy : v^8 ≤ y) : 100000 * v^2 ≤ y := by
  have h : 100000 ≤ v^6 :=
    (by decide : 100000 ≤ 256^6).trans (Nat.pow_le_pow_left hv 6)
  exact (Nat.mul_le_mul_right _ h).trans (by rw [show v^6*v^2 = v^8 by ring]; exact hy)

private theorem retry_room (hv : 256 ≤ v) (hy : v^8 ≤ y) (hy' : y-τ ≤ y')
    (low : 2000*v^2 ≤ τ) (hi : τ ≤ y/10) (hu : u ≤ v^2)
    (jump : Z'+2000*v^2 ≤ Z+μ) :
    score y Z + 1 ≤ (y'^2-τ + 2^(y'-Z')) * 2^(τ-3*u-1000*v^2-1) * 2^μ := by
  let n := τ-3*u-1000*v^2-1
  have v2 : 256 ≤ v^2 := by nlinarith
  have ylarge := long hv hy
  have nlow : 4 ≤ n := by unfold n; omega
  have m : 16 ≤ 2^n * 2^μ := by
    rw [← pow_add]
    exact (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have small : y^2 + 1 ≤ (y'^2-τ) * (2^n * 2^μ) := by
    have grow := Nat.pow_le_pow_left (show y ≤ 2*y' by omega) 2
    rw [mul_pow] at grow
    have pos : 1 ≤ y' := by omega
    have sq : y' ≤ y'^2 := by nlinarith
    have := Nat.mul_le_mul_left (y'^2-τ) m
    omega
  have large : 2^(y-Z) ≤ 2^(y'-Z') * (2^n * 2^μ) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  rw [mul_assoc, add_mul]
  unfold score
  change _ ≤ (y'^2-τ) * (2^n * 2^μ) + 2^(y'-Z') * (2^n * 2^μ)
  omega

private theorem spill_room (hv : 256 ≤ v) (hy : v^8 ≤ y) (hy' : y-τ ≤ y')
    (hi : τ ≤ y/10) (hu : u ≤ v^2) (hz : 4000*v^2 ≤ Z) :
    score y Z + 1 ≤ 2^(y'-5*v^2-1) * 2^(τ-3*u-1000*v^2-1) := by
  let n := y-1010*v^2-2
  have v2 : 256 ≤ v^2 := by nlinarith
  have ylarge := long hv hy
  have hn : 256 ≤ n := by unfold n; omega
  have a : y^2 ≤ 2^n := reserve hn (by unfold n; omega)
  have b : 2^(y-Z) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have c : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  rw [← pow_add]
  calc
    _ ≤ 4 * 2^n := by unfold score; omega
    _ = 2^(n+2) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold n; omega)

/-- The probability transition, using only a lower bound on y' and
no assumption on how the number of schedules is obtained. -/
theorem drop_numeric {N : ℕ} (hv : 256 ≤ v) (hy : v^8 ≤ y) (hy' : y-τ ≤ y')
    (low : 2000*v^2 ≤ τ) (hi : τ ≤ y/10) (hu : u ≤ v^2)
    (hz : 4000*v^2 ≤ Z) (jump : Z'+2000*v^2 ≤ Z+μ)
    (positions : N ≤ 2^(3*τ)) :
    Drop (2^τ) (2^μ) N (2^(τ-3*u-1000*v^2)) (2^(v^2))
      (2^(y'-v^2)) (score y' Z') (score y Z) := by
  refine ⟨2^(τ-3*u-1000*v^2-1), τ, y'^2-τ + 2^(y'-Z'),
    2^(y'-5*v^2), 3*τ, 2^(y'-5*v^2-1), ?_, by positivity, ?_, le_rfl, ?_,
    retry_room hv hy hy' low hi hu jump, positions, ?_, spill_room hv hy hy' hi hu hz⟩
  · have v2 : 256 ≤ v^2 := by nlinarith
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    omega
  · have large := long hv hy
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  · unfold score
    have h : y' ≤ y'^2 := by nlinarith
    omega
  · have v2 : 256 ≤ v^2 := by nlinarith
    have large := long hv hy
    have h : 3*τ ≤ y'-5*v^2-1 := by omega
    have fit := h.trans (Nat.lt_two_pow_self (n := y'-5*v^2-1)).le
    have eq : 2^(y'-5*v^2) = 2^(y'-5*v^2-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega

lemma risk_top (e : ℕ) : risk e ≤ 1 := by
  simpa only [risk, pow_zero] using risk_mono (Nat.zero_le e)

theorem t_range (B v₀ i : ℕ) :
    0 ≤ t B v₀ i ∧ t B v₀ i ≤ p B v₀/4 ∧ t B v₀ i ≤ 1 := by
  have h : 0 ≤ p B v₀ := (risk_pos _).le
  have h' : p B v₀ ≤ 1 := risk_top _
  have low := mul_nonneg h (risk_pos i).le
  have top := mul_le_of_le_one_right h (risk_top i)
  unfold t
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Height constant at level zero. The parameter v is the initial v₀. -/
def ratio (B v : ℕ) := risk (4000*v^2 + 4 + (100*B*v + 4))

lemma zero_rates (B v : ℕ) :
    2 * risk (100*B*v+4) ≤ p B v ∧ p B v ≤ 1 ∧
    2 * risk (100*B*v+4) ≤ t B v 0 ∧ t B v 0 ≤ 1 := by
  have he : risk (100*B*v+4) = p B v * ((1:ℝ)/2)^4 := pow_add _ _ _
  have eq : t B v 0 = p B v / 8 := by norm_num [t,risk]
  have hp : 0 < p B v := risk_pos _
  exact ⟨by linarith, risk_top _, by linarith, (t_range B v 0).2.2⟩

end MaximumTransversals.Prob
end
