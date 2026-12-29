import Lax490680Proofs.SampleLift
import Lax490680Proofs.SharpLists

namespace Lax490680Proofs

/-! Margins for whole slots and individual exterior vertices.
A permanent position erased by the outer promotion loses at most
a factor of four in the probability estimate. -/

open Finset MaximumTransversals.Prob MaximumTransversals.Shuffles
open scoped Classical
noncomputable section
namespace Slots.Together

variable {v w B v₀ i τ y Z y' Z' : ℕ}

private lemma gap_aux {m n : ℕ} (h : m+2 ≤ n) : 3 / ((2^n : ℕ) : ℝ) ≤ risk m := by
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have hu : risk m * (2:ℝ)^(m+2) = 4 := by
    rw [pow_add, ← mul_assoc, show risk m * (2:ℝ)^m = 1 by
      unfold risk; rw [← mul_pow]; norm_num]
    norm_num
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (risk_pos m).le
  linarith

theorem price_gap (hv : 256 ≤ v) (hb : B ≤ v) (slow : w ≤ v^2)
    (wide : 1000*B*w ≤ v^2) :
    4 * risk (testCost v) ≤ 1 ∧
    4 * risk (testCost v) + 2 / ((2^(v^2) : ℕ) : ℝ) ≤ p B w := by
  have room : 10*(100*B*w) ≤ v^2 := by linarith
  have size : 10*v + 100 ≤ v^2 := by nlinarith
  have h := fault_margin hv hb slow
  have margin := gap_aux (m := 100*B*w+4) (n := v^2) (by omega)
  have factor : risk (100*B*w+4) = p B w * ((1:ℝ)/2)^4 := pow_add _ _ _
  have top : p B w ≤ 1 := risk_top _
  have pos : 0 < p B w := risk_pos _
  have cut : 2 / ((2^(v^2) : ℕ) : ℝ) ≤ 3 / ((2^(v^2) : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  constructor <;> linarith

theorem vertex_gap (hv : 256 ≤ v) (start : v₀ ≤ v) (grow : v ≤ w) (index : i ≤ v)
    (wide : 1000*B*w ≤ v^2) :
    exRate B v₀ i + 2 / ((2^(v^2) : ℕ) : ℝ) +
      1 / ((2^((200*B+4)*v) : ℕ) : ℝ) ≤ exRate B v₀ (i+1) := by
  have room : (200*B+4)*v ≤ v^2 := by
    have := Nat.mul_le_mul_left (1000*B) grow
    nlinarith
  have pay : 100*(2*B)*v₀ + i + 4 + 2 ≤ (200*B+4)*v := by
    have := Nat.mul_le_mul_left (100*(2*B)) start
    nlinarith
  have margin := gap_aux pay
  have factor : exRate B v₀ (i+1) - exRate B v₀ i = risk (100*(2*B)*v₀ + i + 4) := by
    unfold exRate t p risk
    rw [pow_succ _ i, pow_add _ (100*(2*B)*v₀ + i), pow_add _ (100*(2*B)*v₀)]
    ring
  have cut : 2 / ((2^(v^2) : ℕ) : ℝ) ≤ 2 / ((2^((200*B+4)*v) : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) room))
  have eq : 2 / ((2^((200*B+4)*v) : ℕ) : ℝ) +
      1 / ((2^((200*B+4)*v) : ℕ) : ℝ) =
      3 / ((2^((200*B+4)*v) : ℕ) : ℝ) := by ring
  linarith

/-- Use one bit of the incoming exponential score for choosing a mask.
An arithmetic estimate with twice the schedule count and one eighth of
the omission allowance yields the estimate for the actual parameters,
by doubling h. -/
theorem adjust {T H μ N J ℓ a b : ℕ}
    (margin : 8*H ≤ 2^(τ-1000*v^2))
    (base : Drop T (2^(μ+1)) N H J ℓ a b) :
    Drop T (2^μ) N (2^(τ-1000*v^2)) J ℓ a b := by
  obtain ⟨h,d,e,s,u,j,room,hj,len,units,slack,amp,lists,few,cost⟩ := base
  refine ⟨2*h,d,e,s,u,j,by omega,hj,len,units,slack,?_,lists,few,?_⟩
  · rw [pow_succ] at amp
    exact amp.trans_eq (by ring)
  · exact cost.trans (Nat.mul_le_mul_left _ (by omega))

theorem menu_cost (hv : 256 ≤ v) (next : 1000000*(B+1)*v ≤ w)
    (clip : Z'+w ≤ y') :
    2^((200*B+101)*v) + score y' (Z'+1) ≤ score y' Z' := by
  have fit : (200*B+101)*v + 1 ≤ w := by nlinarith
  have small : 2^((200*B+101)*v) ≤ 2^(y'-(Z'+1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have eq : 2^(y'-Z') = 2^(y'-(Z'+1)) * 2 := by
    conv => lhs; rw [show y'-Z' = y'-(Z'+1)+1 by omega,pow_succ]
  unfold score
  omega

theorem enough_slots {S C K Y : Type}
    [Fintype S] [Fintype C] [Fintype K] [Fintype Y]
    (hv : 256 ≤ v) (height : v^8 ≤ y) (child : y-τ ≤ y')
    (lo : 2000*v^2 ≤ τ) (hi : τ ≤ y/10)
    (reserve : 4000*v^2 ≤ Z) (jump : Z'+2000*v^2 ≤ Z+τ/v^4)
    (teams : Fintype.card C = 2^τ) (plays : Fintype.card S = 2^(τ/v^4))
    (ranks : Fintype.card K = 2^(τ+2*(4000*(B+1)*v)))
    (big : 2^22*(B+1) ≤ v) (colors : Fintype.card Y ≤ 2^(v/10)) :
    Drop (Fintype.card C) (Fintype.card S) (Fintype.card (Slot C K Y))
      (2^(τ-1000*v^2)) (2^(v^2)) (2^(y'-v^2)) (score y' (Z'+1)) (score y Z) := by
  have room : 4000*(B+1)*v ≤ v^2 := by
    have le : 4000*(B+1) ≤ v := by norm_num at big; omega
    exact (Nat.mul_le_mul_right v le).trans_eq (sq v).symm
  have len : v ≤ v^2 := by nlinarith
  rw [teams,plays]
  apply adjust (H := 2^(τ-3*1-1000*v^2))
  · have positive : 256 ≤ v^2 := by nlinarith
    rw [show (8:ℕ) = 2^3 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply drop_numeric (u := 1) hv height child lo hi (by omega) reserve (by omega)
  rw [Fintype.card_sum,Fintype.card_prod,teams,ranks]
  calc
    _ ≤ 2^τ + 2^(τ+2*(4000*(B+1)*v))*2^(v/10) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ colors) _
    _ ≤ 2^(2*τ) + 2^(2*τ) := by
      rw [← pow_add]
      exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by
      rw [← two_mul,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem enough_length {P X Y : Type} [Fintype P] [Fintype X] [DecidableEq Y] {ty : X → Y}
    (hb : 1 ≤ B) (wide : 1000*B*w ≤ v^2)
    (len : ListSize w y' P ty) : ∀ j, 2^(y'-v^2) ≤ (fibre (tag (P := P) ty) j).card := by
  intro j
  have fit : 4*w ≤ v^2 := (Nat.mul_le_mul_right w (show 4 ≤ 1000*B by omega)).trans wide
  exact (Nat.pow_le_pow_right (by decide) (show y'-v^2 ≤ y'-4*w by omega)).trans (len j)

end Slots.Together
end
