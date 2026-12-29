import Lax490680Proofs.Shuffles
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

namespace Lax490680Proofs

/-!
## Uniform finite laws

All randomness below is a uniformly chosen member of a nonempty finite set.
There is no general measure or independence hypothesis.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

variable {Ω Γ I : Type} [Fintype Ω] [Fintype Γ]

def flag (P : Prop) : ℝ := if P then 1 else 0

def chance (F : Ω → Prop) : ℝ := (∑ x, flag (F x)) / Fintype.card Ω

lemma chance_card (F : Ω → Prop) [DecidablePred F] :
    chance F = ((univ.filter F).card : ℝ) / Fintype.card Ω := by
  unfold chance
  rw [← sum_boole F]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : F x <;> simp [flag, hx]

lemma nonneg (F : Ω → Prop) : 0 ≤ chance F := by
  rw [chance_card]
  positivity

lemma top (F : Ω → Prop) : chance F ≤ 1 := by
  rw [chance_card]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

lemma certain [Nonempty Ω] : chance (fun _ : Ω => True) = 1 := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [chance, flag, hp]

lemma mono {F G : Ω → Prop} (h : ∀ x, F x → G x) : chance F ≤ chance G := by
  rw [chance_card, chance_card]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (show univ.filter F ⊆ univ.filter G from fun x hx =>
      mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩))) (Nat.cast_nonneg _)

/-- Count a witness or several witnesses for each outcome. -/
lemma charge (U : Finset I) (F : Ω → Prop) (G : I → Ω → Prop) (b : ℝ)
    (h : ∀ x, F x → b ≤ ((U.filter (fun i => G i x)).card : ℝ)) :
    b * chance F ≤ ∑ i ∈ U, chance (G i) := by
  unfold chance
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← mul_assoc, sum_comm (s := U), mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have bound : (∑ i ∈ U, flag (G i x)) = ((U.filter (fun i => G i x)).card : ℝ) :=
    sum_boole (fun i => G i x) U
  rw [bound]
  by_cases hf : F x
  · simpa [flag, hf] using h x hf
  · simp [flag, hf]

lemma join_le (U : Finset I) (G : I → Ω → Prop) :
    chance (fun x => ∃ i ∈ U, G i x) ≤ ∑ i ∈ U, chance (G i) := by
  rw [← one_mul (chance _)]
  apply charge
  rintro x ⟨i, hi, h⟩
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩⟩)

lemma join_bound (U : Finset I) (G : I → Ω → Prop) {p : ℝ}
    (h : ∀ i ∈ U, chance (G i) ≤ p) :
    chance (fun x => ∃ i ∈ U, G i x) ≤ U.card * p := by
  exact (join_le U G).trans ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]))

lemma perm (e : Ω ≃ Γ) (F : Γ → Prop) :
    chance (fun x => F (e x)) = chance F := by
  unfold chance
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun x => flag (F x))]

lemma slices (F : Ω → Γ → Prop) :
    chance (fun x : Ω × Γ => F x.1 x.2) = (∑ x, chance (F x)) / Fintype.card Ω := by
  unfold chance
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]

lemma fix [Nonempty Ω] (F : Ω → Γ → Prop) {p : ℝ}
    (h : chance (fun x : Ω × Γ => F x.1 x.2) ≤ p) :
    ∃ x, chance (F x) ≤ p := by
  rw [slices] at h
  have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ x, chance (F x)) ≤ ∑ _x : Ω, p := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact (div_le_iff₀ hp).mp h
  obtain ⟨x, _, h'⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨x, h'⟩

lemma all_coordinates [Fintype I] [DecidableEq I] (F : I → Ω → Prop) :
    chance (fun g : I → Ω => ∀ i, F i (g i)) = ∏ i, chance (F i) := by
  classical
  let B (i : I) := univ.filter (F i)
  have he : (univ.filter (fun g : I → Ω => ∀ i, F i (g i))) = Fintype.piFinset B := by
    ext g
    simp [Fintype.mem_piFinset, B]
  rw [chance_card, he, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib]
  exact prod_congr rfl fun i _ => (chance_card (F i)).symm

end MaximumTransversals.Prob
end
