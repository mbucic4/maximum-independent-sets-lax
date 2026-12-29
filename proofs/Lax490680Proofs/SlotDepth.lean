/-
A local induction instead of choosing a terminal depth. At a large
target the next call is also strong, or one amplification pays for
a weak call. A weak call decreases its allowed loss at every step.
-/
import Lax490680Proofs.StepPower
import Lax490680Proofs.SlotSimple

namespace Lax490680Proofs

namespace Nested.Numbers

structure Growth (B C D E : ℕ) : Prop where
  pos : 1 ≤ B
  high : 1000000*(B+1) ≤ C
  tall : 128*(B+1)*(E+1)+2 ≤ D
  short : D ≤ C
  slow : ∀ a b : ℕ, (20*B)*a+a ≤ (20*B)*b → 2*C^20*a^E ≤ b^E

variable {B C D E v w y z Z u τ : ℕ}

theorem growth (B : ℕ) (bp : 1 ≤ B) :
    ∃ C D E : ℕ, Growth B C D E ∧ C = D^2 := by
  let m := 1000000*(B+1)^2
  let D := 2^m
  let C := D^2
  let E := 20*B*(40*m+1)
  have size : 256 ≤ m := by unfold m; nlinarith
  have high : m^2 ≤ D := (Nat.pow_le_pow_right (n := m) (by omega)
    (show 2 ≤ 16 by decide)).trans (power16 _ size)
  have short : D ≤ C := by unfold C; nlinarith
  refine ⟨C,D,E,⟨bp,?_,?_,short,?_⟩,rfl⟩
  · refine le_trans ?_ (high.trans short)
    have : 1000000*(B+1) ≤ m := by unfold m; nlinarith
    nlinarith
  · refine le_trans ?_ high
    unfold E m
    nlinarith
  · intro a b h
    have d := twice (show 1 ≤ 20*B by omega) h
    have q := Nat.pow_le_pow_left d (40*m+1)
    rw [mul_pow,←pow_mul,←pow_mul] at q
    have eq : 2*C^20 = 2^(40*m+1) := by
      unfold C D
      rw [←pow_mul,←pow_mul,show m*(2*20) = 40*m by ring,pow_succ,Nat.mul_comm 2]
    rw [eq]
    exact q

def Valid (D E v y Z : ℕ) : Prop :=
  4000*v^2 ≤ Z ∧ (v^(D+16) ≤ y ∨ y^E * v^10 ≤ Z^(E+1))

theorem soft (gr : Growth B C D E) (drop : (20*B)*z+z ≤ (20*B)*y)
    (wide : 4000*(E+1)*v^2 ≤ v^10) (room : 4000*w^2+2000*v^2 ≤ v^10)
    (active : v^10 ≤ y) (next : w ≤ C^2*v) (debt : y^E * v^10 ≤ Z^(E+1)) :
    Valid D E w z (Z-2000*v^2) := by
  have large : v^10 ≤ Z := by
    by_contra! h
    have le : (v^10)^(E+1) ≤ Z^(E+1) := by
      rw [pow_succ]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left active E)).trans debt
    exact (Nat.pow_lt_pow_left h (Nat.succ_ne_zero E)).not_ge le
  refine ⟨by omega,Or.inr ?_⟩
  have small := gr.slow z y drop
  have keep := keep_half (d := 2000*v^2) (n := E)
    (show 2*(E+1)*(2000*v^2) ≤ Z by nlinarith only [wide,large])
  have pay : 2*(z^E*w^10) ≤ 2*(Z-2000*v^2)^(E+1) := by
    calc
      _ ≤ 2*(z^E*(C^2*v)^10) := by gcongr
      _ = 2*C^20*z^E*v^10 := by rw [mul_pow,←pow_mul]; ring
      _ ≤ y^E * v^10 := Nat.mul_le_mul_right _ small
      _ ≤ _ := debt.trans keep
  omega

theorem floor_bound {n a : ℕ} (big : n ≤ a) (pos : 0 < n) :
    a ≤ 2*n*(a/n) := by
  have large := Nat.mul_le_mul_left n ((Nat.le_div_iff_mul_le pos).mpr
    (show 1*n ≤ a by simpa using big))
  rw [Nat.mul_one] at large
  have := Nat.div_add_mod a n
  have := Nat.mod_lt a pos
  rw [Nat.mul_assoc]
  omega

theorem credit_pivot (bp : 0 < B) (cover : 40*B ≤ v) (big : 10*B ≤ y)
    (step : v^4 ≤ y/(10*B)) :
    y ≤ v^5*(y/(10*B)/v^4) := by
  have h := floor_bound big (by omega)
  have f := floor_bound step (Nat.pow_pos (by omega))
  have d : 2*(10*B)*(2*v^4) ≤ v^5 := by
    calc
      _ = 40*B*v^4 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ cover).trans_eq (pow_succ' v 4).symm
  refine h.trans ((Nat.mul_le_mul_left _ f).trans ?_)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ d

theorem shrinking (bp : 1 ≤ B) (large : 4 ≤ y/(10*B))
    (top : z ≤ y-y/(10*B)+1) : 20*B*z+z ≤ 20*B*y := by
  have cap := Nat.div_mul_le_self y (10*B)
  have f := Nat.div_add_mod y (10*B)
  have r := Nat.mod_lt y (show 0 < 10*B by omega)
  have size : y/(10*B) ≤ y := Nat.div_le_self _ _
  have small : z ≤ y := by omega
  have sub : z+y/(10*B) ≤ y+1 := by omega
  have l := Nat.mul_le_mul_left (20*B) sub
  have a := Nat.mul_le_mul_left (10*B) large
  nlinarith only [small,l,f,r,a]

end Nested.Numbers
