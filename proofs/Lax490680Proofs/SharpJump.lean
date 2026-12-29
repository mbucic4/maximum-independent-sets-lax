/-
One deterministic transition for the displayed loss. If the branch
width is capped, its amplification pays even the child's entire power
cap. Otherwise the geometric-mean term falls and the linear clip falls.
-/
import Lax490680Proofs.SharpPotential

namespace Lax490680Proofs

namespace Nested.Numbers

variable {B C D E v w y z τ : ℕ}

private theorem cap_paid (gr : Growth B C D E) (q : Large B C D E v) :
    (C*v)^(D+16) ≤ v^(2*(D+16))/v^4 := by
  have large := q.pos
  have high := gr.high
  have little : C^2 ≤ v :=
    (Nat.pow_le_pow_right (by omega) (by decide)).trans q.c
  have tiny : C ≤ v := (show C ≤ C^2 by nlinarith).trans little
  have power : C^(D+16)*v^4 ≤ v^(D+16) := by
    calc
      _ = C^(D+8)*(C^2)^4*v^4 := by rw [← pow_mul,← pow_add]
      _ ≤ v^(D+8)*v^4*v^4 := by gcongr
      _ = v^(D+16) := by rw [← pow_add,← pow_add]
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_pow,mul_right_comm]
  exact (Nat.mul_le_mul_right _ power).trans_eq (by rw [←pow_add,two_mul])

private theorem pivot_debt {μ : ℕ} (ample : 5*(E+1)+20 ≤ D+16)
    (wide : w^10 ≤ v^20)
    (vp : 1 ≤ v) (high : v^(D+16) ≤ y) (smaller : z ≤ y) (paid : y ≤ v^5*μ) :
    debt E w z ≤ μ := by
  let q := v^5
  have pay : q^E * w^10 ≤ μ := by
    apply le_of_mul_le_mul_left _ (show 0 < q by unfold q; positivity)
    calc
      _ = q^(E+1)*w^10 := by rw [pow_succ]; ring
      _ ≤ q^(E+1)*v^20 := Nat.mul_le_mul_left _ wide
      _ = v^(5*(E+1)+20) := by unfold q; rw [←pow_mul,←pow_add]
      _ ≤ _ := (Nat.pow_le_pow_right vp ample).trans (high.trans paid)
  apply debt_le
  calc
    _ ≤ (q*μ)^E * w^10 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (smaller.trans paid) E)
    _ = μ^E*(q^E*w^10) := by rw [mul_pow]; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ pay).trans_eq (pow_succ _ _).symm

/-- Exact update. The child exponent may be either of the two integer
roundings produced by taking a quotient after the two quotas. -/
theorem loss_jump (gr : Growth B C D E) (q : Large B C D E v)
    (level : v^10 < y) (step : Advance B C v (C*v))
    (eq : τ = min (v^(2*(D+16))) (y/(10*B)))
    (many : 10000*v^2 ≤ τ) (span : v^4 ≤ τ)
    (top : z ≤ y-τ+1) :
    loss D E (C*v) z + 2000*v^2 ≤ loss D E v y + τ/v^4 := by
  let w := C*v
  have hv := q.pos
  have big := q.big
  have bp := gr.pos
  have ht := gr.tall
  have floor := (loss_bounds (D:=D) (E:=E) (by omega : 100 ≤ v)
    ((Nat.pow_le_pow_right (by omega) (show 8 ≤ 10 by decide)).trans level.le)).1
  have hit : loss D E w z ≤ τ/v^4 → loss D E w z + 2000*v^2 ≤ loss D E v y + τ/v^4 :=
    fun h => by omega
  rcases le_total (v^(2*(D+16))) (y/(10*B)) with high|low
  · have full : τ = v^(2*(D+16)) := eq.trans (min_eq_left high)
    apply hit
    unfold loss
    rw [full]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (cap_paid gr q))
  have part : τ = y/(10*B) := eq.trans (min_eq_right low)
  have size := Nat.div_le_self y (10*B)
  have sq : v ≤ v^2 := by nlinarith
  have forward : v ≤ w := step.forward
  have sm : z < y := by omega
  have w10 : w^10 ≤ v^20 := by
    have := Nat.pow_le_pow_left step.ub 10
    rw [← pow_mul] at this
    exact this
  rcases le_or_gt (v^(D+16)) y with high|low
  · apply hit
    have cover : y ≤ v^5*(τ/v^4) := by
      rw [part]
      exact credit_pivot bp (by omega) (by omega) (by omega)
    have val := pivot_debt (D:=D) (E:=E) (by nlinarith) w10
      (by omega) high sm.le cover
    unfold loss
    exact (min_le_right _ _).trans ((min_le_left _ _).trans val)
  have falling : debt E w z ≤ debt E v y - 2000*v^2 := by
    have drop := shrinking bp (by omega : 4 ≤ y/(10*B)) (by omega : z ≤ y-y/(10*B)+1)
    have wide : 4000*(E+1)*v^2 ≤ v^10 := by
      refine (Nat.mul_le_mul_right _ q.exp).trans ?_
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have late : z < w^(D+16) :=
      (sm.trans low).trans_le (Nat.pow_le_pow_left step.forward _)
    have h := soft gr drop wide step.room level.le step.slow (debt_spec E v y)
    exact debt_le (h.2.resolve_left late.not_ge)
  have credit : 4000*v^2 ≤ debt E v y :=
    floor.trans ((min_le_right _ _).trans (min_le_left _ _))
  change loss D E w z + 2000*v^2 ≤ _
  have down : z + 2000*v^2 ≤ y := by omega
  have clipped : (z-w) + 2000*v^2 ≤ y-v := by omega
  unfold loss
  rw [min_eq_left (show debt E v y ≤ v^(D+16) from debt_le (by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left low.le _) (level.le.trans low.le)))]
  exact (le_min ((Nat.add_le_add_right (min_le_left _ _) _).trans clipped)
    ((Nat.add_le_add_right ((min_le_right _ _).trans (min_le_left _ _)) _).trans
      (by omega))).trans (Nat.le_add_right _ _)

end Nested.Numbers
