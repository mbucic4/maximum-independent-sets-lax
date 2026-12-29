/-
The dependence of the initial scale on the distance from 1/2.
A seed of logarithmic scale works uniformly in the target.
-/
import Lax490680Proofs.SharpMain

import Lax490680.Endpoint

namespace Lax490680Proofs
open Finset
open scoped Classical
namespace Slots
open MaximumTransversals.Interference.Adjustment MaximumTransversals.Prob
private theorem seedSizeFloor {h s q : ℕ} {Γ : SimpleGraph (Fin q)} {C : Finset (Fin q)}
    (o : Options Γ C h s) (large : 1024 ≤ h) (positive : 4 ≤ q)
    (close : h*q ≤ 2*(h+3)*s) : h ≤ s := by
  let : Nonempty (Fin q) := ⟨⟨0,by omega⟩⟩
  obtain ⟨P,hit,small⟩ := Lax490680.Endpoint.endpoint Γ
  rw [Fintype.card_fin,o.value] at small
  have high : h < P.card := by
    by_contra! hP
    obtain ⟨I,ok,size,avoid⟩ := o.full P hP
    exact hit _ ok (size.trans o.value.symm) avoid
  have lo : h + 2*s ≤ q + 1 := by omega
  nlinarith [Nat.mul_le_mul_left h lo]

/-- A fixed seed exponent suffices once the density gap is at least 2^(-j). -/
theorem seedAt {d j : ℕ} (ready : j+20 ≤ d) {c : ℝ}
    (margin : c + (1/2)^j ≤ 1/2) :
    ∃ (γ : ℝ) (Q : Type) (_ : Fintype Q) (s : ℕ)
      (_ : Stock Q Q id s (2^d) Finset.Nonempty),
      BlockSize γ (1000*d) (Fintype.card Q) (Fintype.card Q) s ∧
        2^d ≤ s ∧ (1+2*γ)*(2*c) ≤ 1 := by
  let γ := ((1:ℝ)/2)^(j+10)
  have pos : 0 < γ := by unfold γ; positivity
  have small : γ ≤ 1/1024 := by
    have := risk_mono (Nat.le_add_left 10 j)
    norm_num [γ,risk] at this ⊢
    exact this
  have gap : γ ≤ (1/2-c)/2 := by
    have le : γ ≤ ((1:ℝ)/2)^(j+1) := risk_mono (by omega)
    rw [pow_succ] at le
    linarith
  have large : 10 ≤ d := by omega
  have big : 1024 ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 10 ≤ d+1 by omega)
  obtain ⟨q,s,Γ,C,o,_,_,hp,bound,_,high,low⟩ := seed_options (2^(d+1)) big
  have floor := seedSizeFloor o big hp low
  let Q := Bool × Fin q
  have n : Fintype.card Q = 2*q := by simp [Q]
  have fit : 2^d ≤ s := (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)).trans floor
  have step : 6 ≤ γ*2^(d+1) := by
    have ge : (2:ℝ)^(j+10+3) ≤ (2:ℝ)^(d+1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_left ge pos.le)
    unfold γ
    rw [pow_add _ (j+10) 3, ← mul_assoc, ← mul_pow]
    norm_num
  have slack : eps (1000*d) ≤ γ/2 := by
    unfold eps
    rw [div_le_iff₀ (by positivity)]
    have le : (2:ℝ)^(d+1) ≤ 2^(1000*d/4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [mul_le_mul_of_nonneg_left le pos.le]
  have o' : Options Γ C (2*2^d) s := by rwa [← pow_succ']
  let b : Stock Q Q id (2*s) (2^d) Finset.Nonempty :=
    ⟨First.graph Γ C,fun _ _ _ e => e.ne,fun z => First.cap z o,fun z => First.sturdy z o'⟩
  refine ⟨γ,Q,inferInstance,2*s,b,?_,by omega,by nlinarith⟩
  rw [n]
  refine ⟨small,by linarith,by omega,by omega,le_rfl,?_,by omega,by omega,?_⟩
  · rw [← pow_mul] at bound
    apply (Nat.mul_le_mul_left _ bound).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have near : (2:ℝ)^(d+1)*q ≤ 2*(2^(d+1)+3)*s := by exact_mod_cast low
    have enlarge : 2^(d+1)+3 ≤ (1+γ-eps (1000*d))*2^(d+1) := by
      nlinarith only [step,mul_le_mul_of_nonneg_right slack
        (show (0:ℝ) ≤ 2^(d+1) by positivity)]
    push_cast
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(d+1) by positivity)
    nlinarith only [near,mul_le_mul_of_nonneg_right enlarge (Nat.cast_nonneg s : (0:ℝ) ≤ s)]

end Slots
