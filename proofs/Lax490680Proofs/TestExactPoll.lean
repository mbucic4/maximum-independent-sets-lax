/-
A fixed prediction for every base point from full-line success. The
line choices are uniform and include the zero direction. Directional
exceptions are bounded with a denominator independent of the field.
-/
import Lax490680Proofs.TestExactLine

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A J : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype A]
  {d : ℕ}

def Tested (d : ℕ) (W : J → A → F) : Prop :=
  4096*miss (Pass d W) ≤ Fintype.card (A × A)

def predict (d : ℕ) (W : J → A → F) (x : A) : J → F :=
  if h : ∃ p, Cost (Approx d W x p) 2 then h.choose else fun _ => 0

private theorem covers {Y : Type} [Fintype Y] {p q : Y → Prop}
    (h : ∀ y, p y → q y) : miss q ≤ miss p :=
  card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp hy).2 (h y a)⟩

private theorem vary {Y : Type} [Fintype Y] (p : Y × Y → Prop) :
    miss p = ∑ y, miss (fun z => p (y,z)) := by
  simp only [miss_sum,Fintype.sum_prod_type]

private theorem row_mass {W : J → A → F} (x : A) (large : 4096 ≤ Fintype.card F)
    (test : Tested d W) : Cost (fun z : A × A => Rows d W x z.1 z.2) 1 := by
  let R (z : A × A) (t : F) := Pass d W (x+t • z.2,z.1)
  let n (z : A × A) := miss (R z)
  have bound : 4096 * ∑ z, n z ≤
      Fintype.card F * Fintype.card (A × A) + 4096 * Fintype.card (A × A) := by
    have swap : ∑ z, n z = ∑ t : F, miss (fun z => R z t) := by
      simp only [n,miss_sum]
      exact sum_comm
    rw [swap,mul_sum]
    calc
      _ ≤ ∑ t : F, (Fintype.card (A × A) +
          if t = 0 then 4096*Fintype.card (A × A) else 0) := by
        apply sum_le_sum
        intro t _
        by_cases ht : t = 0
        · rw [if_pos ht]
          exact (Nat.mul_le_mul_left 4096 (card_le_univ _)).trans (Nat.le_add_left _ _)
        · rw [if_neg ht,add_zero]
          let e := (Equiv.prodComm A A).trans (Equiv.prodCongr (rayEquiv x t ht) (Equiv.refl A))
          exact (Nat.mul_le_mul_left _ (miss_bij e (Pass d W)).le).trans test
      _ = _ := by simp [sum_add_distrib]
  let ok (z : A × A) := 16*n z ≤ Fintype.card F
  have high : Fintype.card F * miss ok ≤ 16 * ∑ z, n z := by
    rw [miss_sum, mul_sum, mul_sum]
    apply sum_le_sum
    intro z _
    by_cases h : ok z
    · simp [h]
    · rw [if_pos h,mul_one]
      exact le_of_not_ge h
  change 64 * miss ok ≤ 1 * Fintype.card (A × A)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card F by omega)
  nlinarith only [bound,high,Nat.mul_le_mul_right (Fintype.card (A × A)) large,
    Nat.zero_le (Fintype.card (A × A))]

private theorem fixLeft (p : A × A → Prop) (h : Cost p 2) :
    ∃ u, Cost (fun v => p (u,v)) 2 := by
  by_contra! fail
  have bad : ∑ _u : A, 2 * Fintype.card A <
      ∑ u, 64 * miss (fun v => p (u,v)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun u _ => lt_of_not_ge (fail u)
  rw [sum_const,card_univ,Nat.nsmul_eq_mul,← mul_sum,← vary] at bad
  unfold Cost at h
  rw [Fintype.card_prod] at h
  nlinarith only [bad,h]

/-- At every specified point the same predictor works for all predicates
that meet the line hypothesis. It is determined by the table alone. -/
theorem decided {W : J → A → F} (x : A) (large : 4096 ≤ Fintype.card F)
    (room : 4*d ≤ Fintype.card F) (test : Tested d W) :
    Cost (Approx d W x (predict d W x)) 2 := by
  have h₁ := row_mass x large test
  have h₂ := h₁.bij (Equiv.prodComm A A)
  obtain ⟨u,ok⟩ := fixLeft _ (h₁.and h₂)
  have both : Cost (fun v => Joint d W x u (u+v)) 2 := by
    exact (Nat.mul_le_mul_left _ (covers (p := fun v => Rows d W x u v ∧ Rows d W x v u) fun _ h => plane room h.1 h.2)).trans ok
  obtain ⟨v,p,a,_⟩ := both.witness (by decide)
  have enough : Cost (Approx d W x p) 2 := by
    unfold Cost
    rw [← miss_bij (Equiv.addLeft u) (Approx d W x p)]
    refine (Nat.mul_le_mul_left _ (covers ?_)).trans both
    intro w h
    obtain ⟨q,b,c⟩ := h
    rw [unique room a b]
    exact c
  have ex : ∃ p, Cost (Approx d W x p) 2 := ⟨p,enough⟩
  rw [predict,dif_pos ex]
  exact ex.choose_spec

end ShortClauses.ExactLine
