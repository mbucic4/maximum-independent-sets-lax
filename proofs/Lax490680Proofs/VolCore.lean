/-
Pay for multiplicative order costs and target rounding simultaneously.
Everything except the density comparison stays in the natural numbers.
-/
import Lax490680Proofs.Vol

namespace Lax490680Proofs

namespace Slots.Vol
variable {v n t N T m a U P R H w B : ℕ}

theorem power (i : ℕ) {j : ℕ} (h : i ≤ j) : 2^i ≤ 2^j :=
  Nat.pow_le_pow_right (by decide) h

theorem shift {α β : ℝ} (slack : α + eps v / 2 ≤ β)
    (small : β ≤ 2) (pos : 0 ≤ β) (old : (n : ℝ) ≤ α*t)
    (more : 16*2^(v/4)*N ≤ (16*2^(v/4)+1)*(m*n))
    (lost : 16*2^(v/4)*(m*t) ≤ 16*2^(v/4)*T + m*t) : (N : ℝ) ≤ β*T := by
  let d := (↑(2^(v/4) : ℕ) : ℝ)
  have dp : 0 < d := by unfold d; positivity
  have inv : eps v*d = 1 := eps_cast v
  have step : (16*d+1)*α ≤ 16*d*β-β := by
    nlinarith only [mul_le_mul_of_nonneg_right slack dp.le,inv,slack,small,eps_pos v]
  have lt : 16*d*((m:ℝ)*t) ≤ 16*d*T+m*t := by unfold d; exact_mod_cast lost
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16*d by positivity)
  calc
    _ ≤ (16*d+1)*((m:ℝ)*n) := by unfold d; exact_mod_cast more
    _ ≤ (16*d+1)*((m:ℝ)*(α*t)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left old (Nat.cast_nonneg _)) (by positivity)
    _ = ((16*d+1)*α)*((m:ℝ)*t) := by ring
    _ ≤ (16*d*β-β)*((m:ℝ)*t) := mul_le_mul_of_nonneg_right step (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left lt pos]

theorem loss {z h : ℕ} (large : 100 ≤ v) (_high : 2*v ≤ z) (low : v+h ≤ z) :
    16*2^(v/4)*(4*2^h) ≤ 2^z := by
  rw [show (16:ℕ) = 2^4 by decide,show (4:ℕ) = 2^2 by decide,
    ← pow_add,← pow_add,← pow_add]
  exact power _ (by omega)

theorem part {D m t : ℕ} (pos : 1 ≤ D) (fit : 16*D*(4*m) ≤ t) : m ≤ t := by
  have := Nat.mul_le_mul_right m pos
  nlinarith

theorem gain {z : ℕ} (large : 100 ≤ v) (high : 2*v ≤ z)
    (low : v+H ≤ z) (target : T = 2^z) (quota : m = 2^H) :
    16*2^(v/4)*(4*m) ≤ T := by rw [target,quota]; exact loss large high low

theorem correction {D k s : ℕ} (h : 16*D*(4*H) ≤ U) (le : H+H ≤ U)
    (target : (U-2*H)*R*s ≤ k) :
    16*D*(U*R*(2*s)) ≤ 16*D*(2*k) + U*R*(2*s) := by
  have eq : U = (U-2*H)+2*H := by omega
  calc
    _ = 16*D*(2*((U-2*H)*R*s)) + 16*D*(2*H)*R*(2*s) := by
      conv => lhs; arg 2; arg 1; arg 1; rw [eq]
      ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ target))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ (show 2*H ≤ 4*H by omega)).trans h)))

theorem blob (hv : 100 ≤ v) (ht : U = 2^(16*v)) (hd : R = U^B)
    (hp : P = 2^(15*v)) (sites : a ≤ 2^(v/10)) :
    a*R*(U+3*P) ≤ 2^(32*(B+1)*v) := by
  have step : U+3*P ≤ 4*U := by rw [hp,ht]; have := power (15*v) (show 15*v ≤ 16*v by omega); omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ sites) step).trans
  rw [hd,ht,show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add,← pow_add,← pow_add]
  apply power
  rw [show 32*(B+1)*v = 32*v*B + 32*v by ring, show 16*v*B = 16*(v*B) by ring,
    show 32*v*B = 32*(v*B) by ring]
  omega

end Slots.Vol
