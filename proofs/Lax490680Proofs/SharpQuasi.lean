/-
Uniform dyadic statement. Only the gap exponent j varies. In particular
the constants that occur in the bound do not depend on the target.
-/
import Lax490680Proofs.SharpSeedAt

import Lax490680.Construction

namespace Lax490680Proofs

open Finset MaximumTransversals
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers MaximumTransversals.Prob

theorem dyadic_rate {d B M : ℕ} (big : 1000000*(B+1) ≤ d) (power : 8 ≤ M) :
    risk (d^(2*M+1)) ≤ rate B (1000*d) M / 2 / 2 ∧
    rate B (1000*d) M * (2:ℝ)^((1000*d)^8) ≤ 1 := by
  let v := 1000*d
  let m := max (v^M) (4*v)+4 + (100*(2*B)*v+4)
  have pd : 3 ≤ d := by omega
  have pow : v^M ≤ d^(2*M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by unfold v; nlinarith) _
  have small : 4*v + 100*(2*B)*v+10 ≤ d^(2*M) := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < d by omega) (show 2 ≤ 2*M by omega))
    unfold v
    nlinarith [Nat.mul_le_mul_right d big]
  have pay : m+2 ≤ d^(2*M+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (d^(2*M)) pd
    unfold m
    omega
  constructor
  · have eq : risk (m+2) = risk m / 2 / 2 := by
      unfold risk
      rw [pow_add]
      ring
    exact (risk_mono pay).trans_eq eq
  · have low : v^8 ≤ m :=
      (Nat.pow_le_pow_right (by unfold v; omega) power).trans
        (by unfold m; omega)
    change risk m * (2:ℝ)^(v^8) ≤ 1
    apply le_trans (mul_le_mul_of_nonneg_right (risk_mono low) (by positivity))
    rw [risk,← mul_pow]
    norm_num

/-- Work at a specified scale instead of discarding the scale information. -/
theorem dyadic_unpadded {B C D E e j d k : ℕ} (u : Settings B C D E e)
    (above : start B C D E ≤ d) (high : 10000000000000 ≤ d)
    (big : 1000000*(B+1) ≤ d) (ready : j+20 ≤ d)
    {c : ℝ} (hc : 0 < c) (margin : c + (1/2)^j ≤ 1/2) :
    Nested.Unpadded c (rate B (1000*d) (D+16)/2) k := by
  have pos := u.growth.pos
  have r := rate_pos B (1000*d) (D+16)
  by_cases hk : 2^((1000*d)^8) ≤ k
  · obtain ⟨γ,Q,fq,s,base,b,sz,reserve⟩ := seedAt ready margin
    have price := rise_price (v := d) (w := 1000*d) (by omega) (by nlinarith)
    have input : Ready base γ B C D E (1000*d) 0 (1000*d) :=
      ⟨large (by omega),Nat.zero_le _,le_rfl,b,⟨1,Equi.ident Q⟩,
        Law.seed Q pos b.sites,initial_cost high,price.trans (sz.trans (by have := b.cap; omega))⟩
    have kp := (show 0 < 2^((1000*d)^8) by positivity).trans_le hk
    have h := (Nat.le_log_iff_pow_le (by decide : 1 < 2) kp.ne').mpr hk
    obtain ⟨low,hi⟩ := target_log kp
    have bound : loss D E (1000*d) (Nat.log 2 k) ≤ (1000*d)^(D+16) :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact (nested u input ⟨h,low,hi⟩).finish b base bound hc reserve
  · apply Nested.small_graph
    · linarith [risk_pos j,show 0 < ((1:ℝ)/2)^j by positivity]
    · have h : (k : ℝ) ≤ (2:ℝ)^((1000*d)^8) := by exact_mod_cast (Nat.le_of_not_ge hk)
      apply le_trans _ (dyadic_rate (M := D+16) big (by omega)).2
      exact mul_le_mul (by linarith) h (by positivity) r.le

end Slots
namespace Nested

/--
---
conclusion: Lax490680.Construction.construct
---
Start with the adjustable dense graph. Build larger blocks, keeping two
consecutive attainable sizes. Induct on the binary height of the target.
When opening the blocks, share positions across schedules and test all
admissible erasure patterns in each unit. The loss is capped at the initial
scale. The survival estimate gives a single graph for every required size.
Small sizes use edgeless graphs.
-/
theorem construction :
    ∃ A F : ℕ, ∀ j : ℕ, ∀ c : ℝ, 0 < c → c + (1/2)^j ≤ 1/2 →
      ∃ β : ℝ, 0 < β ∧ ((1:ℝ)/2)^((A+j)^F) ≤ β/2 ∧
        ∀ k : ℕ, 1 ≤ k → Unpadded c β k := by
  let e := 69360
  let B := 6*e+100
  have pos : 1 ≤ B := by unfold B; omega
  obtain ⟨C,D,E,gr,_⟩ := Numbers.growth B pos
  have u : Slots.Settings B C D E e := ⟨gr,le_rfl,by unfold B; omega⟩
  let A := Numbers.start B C D E + 10000000000000 + 1000000*(B+1)
  refine ⟨A,2*(D+16)+1,?_⟩
  intro j c hc margin
  have high : 1000000*(B+1) ≤ A+j := by unfold A; omega
  have r := Slots.rate_pos B (1000*(A+j)) (D+16)
  refine ⟨Slots.rate B (1000*(A+j)) (D+16)/2,by positivity,
    (Slots.dyadic_rate (M := D+16) high (by omega)).1,?_⟩
  intro k _
  exact Slots.dyadic_unpadded (k := k) u (by unfold A; omega) (by unfold A; omega)
    high (by unfold A; omega) hc margin

end Nested
end
