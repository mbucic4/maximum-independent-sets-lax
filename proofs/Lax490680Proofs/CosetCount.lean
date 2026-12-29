/-
Finite counting estimates for the scalar coset test.
Only the zero parameter on a line is charged at full error.
-/
import Lax490680Proofs.LineSmall
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace Lax490680Proofs

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {Y Z : Type} [Fintype Y] [Fintype Z]

/-- Number of exceptions to a predicate. -/
def miss (p : Y → Prop) : ℕ := (univ.filter fun y => ¬ p y).card

lemma miss_sum (p : Y → Prop) :
    miss p = ∑ y, if ¬ p y then (1 : ℕ) else 0 := by
  exact card_filter _ _

lemma miss_and (p q : Y → Prop) :
    miss (fun y => p y ∧ q y) ≤ miss p + miss q := by
  simp only [miss_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hp : p y <;> by_cases hq : q y <;> simp [hp, hq]

lemma miss_bij (e : Y ≃ Y) (p : Y → Prop) :
    miss (fun y => p (e y)) = miss p := by
  rw [miss_sum, miss_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- An upper bound in units of one sixty-fourth of the space. -/
def Cost (p : Y → Prop) (n : ℕ) : Prop := 64 * miss p ≤ n * Fintype.card Y

namespace Cost
variable {p q : Y → Prop} {n m : ℕ}

lemma and (hp : Cost p n) (hq : Cost q m) :
    Cost (fun y => p y ∧ q y) (n+m) := by
  unfold Cost
  rw [add_mul]
  exact (Nat.mul_le_mul_left _ (miss_and p q)).trans
    (by rw [mul_add]; exact Nat.add_le_add hp hq)

lemma bij (hp : Cost p n) (e : Y ≃ Y) : Cost (fun y => p (e y)) n := by
  unfold Cost
  rw [miss_bij]
  exact hp

lemma fst (hp : Cost p n) (Z : Type) [Fintype Z] :
    Cost (fun y : Y × Z => p y.1) n := by
  have he : miss (fun y : Y × Z => p y.1) = miss p * Fintype.card Z := by
    simp only [miss_sum, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro y _
    rw [mul_comm, ← card_univ (α := Z)]
    exact sum_const_nat (fun _ _ => rfl)
  unfold Cost
  rw [he, Fintype.card_prod, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hp

lemma snd (hp : Cost p n) (Z : Type) [Fintype Z] :
    Cost (fun y : Z × Y => p y.2) n := by
  have he : miss (fun y : Z × Y => p y.2) = Fintype.card Z * miss p := by
    rw [miss_sum, miss_sum, Fintype.sum_prod_type, ← card_univ (α := Z)]
    exact sum_const_nat (fun _ _ => rfl)
  unfold Cost
  rw [he, Fintype.card_prod, mul_left_comm 64, mul_left_comm n]
  exact Nat.mul_le_mul_left _ hp

lemma witness [Nonempty Y] (hp : Cost p n) (hn : n < 64) : ∃ y, p y := by
  by_contra hf
  have h : miss p = Fintype.card Y := by
    have hh : ∀ y, ¬p y := fun y hpy => hf ⟨y,hpy⟩
    simp [miss, hh]
  unfold Cost at hp
  rw [h] at hp
  exact Nat.not_lt_of_le hp (Nat.mul_lt_mul_of_pos_right hn Fintype.card_pos)

end Cost

variable {F A : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype A]

/-- A nonzero time carries the uniform direction to the uniform point. -/
def rayEquiv (a : A) (t : F) (ht : t ≠ 0) : A ≃ A where
  toFun u := a + t • u
  invFun x := t⁻¹ • (x-a)
  left_inv u := by simp [inv_smul_smul₀ ht]
  right_inv x := by simp [smul_inv_smul₀ ht]

/-- From any base point, at least one quarter of directions have ≤1/8 error. -/
lemma many_rays (p : A → Prop) (hp : 16 * miss p ≤ Fintype.card A)
    (a : A) (hQ : 32 ≤ Fintype.card F) :
    Cost (fun u : A => 8 * miss (fun t : F => p (a+t • u)) ≤ Fintype.card F) 48 := by
  let k := fun u : A => miss (fun t : F => p (a+t • u))
  have havg : 16 * ∑ u, k u ≤ Fintype.card F * Fintype.card A + 16 * Fintype.card A := by
    have hsum : ∑ u, k u = ∑ t : F, miss (fun u : A => p (a+t • u)) := by
      simp only [k, miss_sum]
      exact sum_comm
    rw [hsum, mul_sum]
    calc
      _ ≤ ∑ t : F, (Fintype.card A + if t = 0 then 16 * Fintype.card A else 0) := by
        apply sum_le_sum
        intro t _
        by_cases ht : t = 0
        · rw [if_pos ht]
          have h : ∀ q : A → Prop, miss q ≤ Fintype.card A := by
            intro q
            exact (card_filter_le _ _).trans (le_of_eq card_univ)
          exact (Nat.mul_le_mul_left _ (h _)).trans (Nat.le_add_left _ _)
        · rw [if_neg ht, add_zero]
          exact (congrArg (16 * ·) (miss_bij (rayEquiv a t ht) p)).le.trans hp
      _ = _ := by simp [sum_add_distrib]
  let ok := fun u => 8 * k u ≤ Fintype.card F
  have htel : Fintype.card F * miss ok ≤ 8 * ∑ u, k u := by
    rw [miss_sum, mul_sum, mul_sum]
    apply sum_le_sum
    intro u _
    by_cases h : ok u
    · simp [h]
    · rw [if_pos h, mul_one]
      exact le_of_not_ge h
  change 64 * miss ok ≤ 48 * Fintype.card A
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card F by omega)
  calc
    _ = 64 * (Fintype.card F * miss ok) := by ring
    _ ≤ 64 * (8 * ∑ u, k u) := Nat.mul_le_mul_left _ htel
    _ = 32 * (16 * ∑ u, k u) := by ring
    _ ≤ 32 * (Fintype.card F * Fintype.card A + 16 * Fintype.card A) :=
      Nat.mul_le_mul_left _ havg
    _ ≤ Fintype.card F * (48 * Fintype.card A) := by
      have h := Nat.mul_le_mul_right (Fintype.card A) hQ
      rw [mul_add]
      rw [mul_left_comm (Fintype.card F) 48]
      omega

end MaximumTransversals.Scalar.Coset
