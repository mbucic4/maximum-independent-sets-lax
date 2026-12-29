/-
The schedule width is fixed by the scale and the target. Its amplified
loss is prescribed by a single formula at both levels.
-/
import Lax490680Proofs.SharpJump

namespace Lax490680Proofs

namespace Nested.Numbers

variable {B C D E v w y τ : ℕ}

structure SharpChoice (B C D E v y w τ : ℕ) : Prop where
  step : Advance B C v w
  few : 10*B*τ ≤ y
  many : 10000*v^2 ≤ τ
  minsize : v^4 ≤ τ
  limit : τ ≤ 2^(v/10000)
  next : ∀ z, y-τ ≤ z → z ≤ y-τ+1 →
    loss D E w z + 2000*v^2 ≤ loss D E v y + τ/v^4

/-- The scale of the next block and the cap are fixed before k. -/
def quota (B D v y : ℕ) := min (v^(2*(D+16))) (y/(10*B))

theorem sharp_rule (gr : Growth B C D E) (q : Large B C D E v)
    (level : v^10 < y) :
    SharpChoice B C D E v y (C*v) (quota B D v y) := by
  let w := C*v
  let cap := v^(2*(D+16))
  let τ := quota B D v y
  have high := gr.high
  have hi := q.pos
  have big := q.big
  have bp := gr.pos
  have step : Advance B C v w := advance gr q le_rfl
    (Nat.mul_le_mul_right v (show C ≤ C^2 by nlinarith))
  have small : τ ≤ cap := min_le_left _ _
  have bound : 10*B*τ ≤ y :=
      (Nat.mul_le_mul_left _ (min_le_right cap (y/(10*B)))).trans (Nat.mul_div_le _ _)
  have mult : v^24 ≤ cap := Nat.pow_le_pow_right (by omega) (by omega)
  have good : v^4 ≤ y/(10*B) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      _ ≤ v^4*v := Nat.mul_le_mul_left _ (by omega)
      _ ≤ v^10 := by rw [←pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ y := level.le
  have lower : v^4 ≤ τ := le_min ((Nat.pow_le_pow_right (by omega)
    (show 4 ≤ 24 by decide)).trans mult) good
  have many : 10000*v^2 ≤ τ := by
    have le : 10000*v^2 ≤ v^3 := by
      rw [pow_succ v 2, Nat.mul_comm 10000]
      gcongr; omega
    exact le.trans ((Nat.pow_le_pow_right (by omega) (show 3 ≤ 4 by decide)).trans lower)
  have safe : τ ≤ 2^(v/10000) := by
    let d := D+16
    let a := v/(20000*d)
    have h : (100000*d)^2 ≤ v := q.poly
    have pos : 0 < d := by unfold d; omega
    have large : 40000*d ≤ a := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      nlinarith only [h,Nat.zero_le (d*d)]
    have b : v ≤ a^2 := by
      have pay : v ≤ 2*(20000*d)*a := floor_bound (by nlinarith) (by positivity)
      rw [sq]
      rw [← Nat.mul_assoc 2 20000 d] at pay
      exact pay.trans (Nat.mul_le_mul_right _ large)
    calc
      _ ≤ cap := small
      _ ≤ (a^2)^(2*d) := Nat.pow_le_pow_left b _
      _ ≤ (a^16)^(2*d) := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega)
        (show 2 ≤ 16 by decide)) _
      _ ≤ (2^a)^(2*d) := Nat.pow_le_pow_left (power16 _ (by omega)) _
      _ ≤ _ := by
        rw [←pow_mul]
        apply mono
        apply (Nat.le_div_iff_mul_le (by decide)).mpr
        rw [Nat.mul_assoc,show 2*d*10000 = 20000*d by ring]
        exact Nat.div_mul_le_self _ _
  exact ⟨step,bound,many,lower,safe,fun _ _ top =>
    loss_jump gr q level step rfl many lower top⟩

end Nested.Numbers
