import Lax490680Proofs.SlotInner
import Lax490680Proofs.SharpChild
import Lax490680Proofs.Vol

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers

variable {B C D E a q e g p x t v w τ y z Z s : ℕ}

theorem afford (room : 6*e+3 ≤ B) (tp : 1 ≤ t) (hot : 2*g ≤ 2^t)
    (cores : (2^t)^B ≤ p) : 2*g * (((2^t)^6)^e) < p := by
  refine lt_of_lt_of_le ((Nat.mul_le_mul_right _ hot).trans_lt ?_) cores
  rw [←pow_mul,←pow_succ']
  exact Nat.pow_lt_pow_right (one_lt_pow₀ (by decide) (by omega)) (by omega)

theorem inside_budget (room : 6*e+3 ≤ B) (high : 10000000 ≤ v)
    (price : 32*toll (16*v) ≤ a) :
    Budget ((2^(16*v))^B) a 0 (toll (16*v)) (((2^(16*v))^6)^e) ((2^(16*v))^B) := by
  have hot := (rise_price high (show v ≤ v^2 by nlinarith)).trans (mono (show v ≤ 16*v by omega))
  refine ⟨toll_pos _,afford room (by omega) (by omega) le_rfl,?_⟩
  nlinarith only [Nat.mul_le_mul_left ((2^(16*v))^B) price]

theorem outside_budget (room : 6*e+3 ≤ B) (gr : Nested.Numbers.Growth B C D E)
    (large : Large B C D E v) (pick : SharpChoice B C D E v y w τ)
    (lo : y-τ ≤ z) (size : 2^(16*v) ≤ a) (cores : 2^(z-4*w) ≤ p)
    (small : x ≤ p) :
    Budget p a x (toll τ) (((2^τ)^6)^e) p := by
  have high := large.pos
  have many := pick.many
  have bound := pick.step.ub
  have few := pick.few
  have bp := gr.pos
  have vp : v ≤ v^2 := by nlinarith
  have price := fall_price (m := v/10000) (w := v)
    (pick.limit.trans (mono (by omega))) (by omega) (by omega)
  have pay : 40*toll τ ≤ a := by
    have le : 2 * 2^(v/16) ≤ a := by
      rw [Nat.mul_comm,←pow_succ]
      exact (mono (by omega)).trans size
    omega
  have wide : (2^τ)^B ≤ p := by
    rw [←pow_mul,Nat.mul_comm τ B]
    have := Nat.mul_le_mul_right τ bp
    rw [Nat.mul_assoc] at few
    exact (mono (by omega)).trans cores
  have hot : 2*toll τ ≤ 2^τ := (show 2*toll τ ≤ 2^(v/16) by omega).trans
    (mono (by omega))
  refine ⟨toll_pos _,afford room (by omega) hot wide,?_⟩
  nlinarith only [Nat.mul_le_mul_left p pay,Nat.mul_le_mul_left (toll τ) small]

theorem charge {γ : ℝ} (f : FrameSize γ w z a q s p x)
    (high : 100 ≤ v) (big : 1000000*(B+1)*v ≤ w)
    (size : a ≤ 2^(20*(B+1)*v)) :
    2^(3*radius B v)*(q*x) ≤ p := by
  let d := radius B v
  have vp : v ≤ (B+1)*v := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have small : 2^(3*d) * a + 1 ≤ 2^(w/4) := by
    have pay := Nat.mul_le_mul_left (2^(3*d)) size
    rw [←pow_add] at pay
    refine (plus _ _ pay (Nat.one_le_pow _ _ (by decide))).trans (mono ?_)
    unfold d radius
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    nlinarith
  have le := (Nat.mul_le_mul_right (q*x) small).trans f.outside
  have ap : 0 < a := by
    by_contra! h
    have k := f.cap
    have out := f.outside
    have two : 2 ≤ 2^(w/4) := by
      have hw : 4 ≤ w := by nlinarith
      simpa using mono (show 1 ≤ w/4 by omega)
    have := Nat.mul_le_mul_right (q*x) two
    rw [show a = 0 by omega,mul_zero] at k out
    omega
  apply Nat.le_of_mul_le_mul_right _ ap
  change 2^(3*d)*(q*x)*a ≤ p*a
  nlinarith only [le]

end Slots
end
