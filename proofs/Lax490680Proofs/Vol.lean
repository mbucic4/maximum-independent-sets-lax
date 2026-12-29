/-
Integer volumes and density slack for frames and stocks.
Order counts include copies of every promoted vertex at every label.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Lax490680Proofs

noncomputable section
namespace Slots

def eps (v : ℕ) : ℝ := 1 / 2^(v/4)

/-- Current stock has a vertices, q colors, regular target s. -/
structure BlockSize (γ : ℝ) (v a q s : ℕ) : Prop where
  small : γ ≤ 1/1024
  slack : eps v ≤ γ
  scale : 100 ≤ v
  colors : 100 ≤ q
  vertices : q ≤ a
  sites : a ≤ 2^(v/10)
  abundant : 1024 ≤ s
  cap : 2*s ≤ a
  dense : (a : ℝ) ≤ (1+γ-eps v)*(2*s)

/-- Counts for a return assembly. There are p slots of a vertices,
q colors, x exterior vertices per color, and both targets k,k+1. -/
structure FrameSize (γ : ℝ) (v y a q k p x : ℕ) : Prop where
  height : v^8 ≤ y
  low : 2^y ≤ k
  high : k < 2^(y+1)
  cap : 2*(k+1) ≤ p*a+q*x
  dense : (↑(p*a+q*x : ℕ) : ℝ) ≤ (1+γ+eps v)*(2*k)
  outside : 2^(v/4)*(q*x) ≤ p*a+q*x
  wings : 2^(y-4*v) ≤ x

theorem eps_pos (v : ℕ) : 0 < eps v := by
  unfold eps
  positivity

theorem eps_cast (v : ℕ) : eps v * (↑(2^(v/4) : ℕ) : ℝ) = 1 := by
  unfold eps
  push_cast
  exact one_div_mul_cancel (by positivity)

theorem eps_step {v w : ℕ} (h : v+8 ≤ w) : 4*eps w ≤ eps v := by
  have pow : (4:ℝ) * 2^(v/4) ≤ 2^(w/4) := by
    have le : 4 * (2:ℕ)^(v/4) ≤ 2^(w/4) := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast le
  unfold eps
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact pow

namespace BlockSize
variable {γ : ℝ} {v a q s : ℕ} (b : BlockSize γ v a q s)
include b

theorem positive : 0 < γ := (eps_pos v).trans_le b.slack

theorem weak : 1024*a ≤ 1025*(2*s) := by
  have h : (1024:ℝ)*a ≤ 1025*(2*s) := by
    nlinarith only [b.dense, mul_le_mul_of_nonneg_right b.small (Nat.cast_nonneg s : (0:ℝ) ≤ s),
      mul_nonneg (eps_pos v).le (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  exact_mod_cast h

theorem large : 2*a ≤ 5*(s-1) := by
  have := b.weak
  have := b.abundant
  omega

end BlockSize

namespace FrameSize
variable {γ : ℝ} {v y a q s k p x : ℕ} (f : FrameSize γ v y a q k p x)
  (b : BlockSize γ v a q s)
include f b

theorem large : 2*(p*a+q*x) ≤ 5*k := by
  have cost : (1+γ+eps v)*(2*k) ≤ (1+1/1024+1/1024)*(2*k) :=
    mul_le_mul_of_nonneg_right (by linarith [b.small,b.slack]) (by positivity)
  have h : (2:ℝ)*↑(p*a+q*x : ℕ) ≤ 5*k := by
    linarith only [f.dense,cost,Nat.cast_nonneg k (α := ℝ)]
  exact_mod_cast h

theorem bounds : p*a+q*x ≤ 2^(y+3) := by
  have hi := f.high
  have h := f.large b
  rw [show y+3 = y+1+2 by omega, pow_add _ _ 2]
  omega

theorem half : p*a+q*x ≤ 2*(p*a) := by
  have enough : 2 ≤ 2^(v/4) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ v/4 by have := b.scale; omega)
  have lo := (Nat.mul_le_mul_right (q*x) enough).trans f.outside
  omega

theorem cores : 2^(y-4*v) ≤ p := by
  have scale := b.scale
  have high : 4*v ≤ y :=
    (show 4*v ≤ v^2 by nlinarith).trans ((Nat.pow_le_pow_right (by omega) (by decide)).trans f.height)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(4*v) by positivity)
  rw [← pow_add,Nat.sub_add_cancel high]
  apply f.low.trans
  have := f.cap
  have := f.half b
  exact (show k ≤ p*a by omega).trans
    (Nat.mul_le_mul_left _ (b.sites.trans (Nat.pow_le_pow_right (by decide) (by omega))))

end FrameSize
end Slots
