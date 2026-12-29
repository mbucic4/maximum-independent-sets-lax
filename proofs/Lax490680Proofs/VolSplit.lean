/-
A common bound for opening one layer, at a terminal or a return step.
Only the new inner senders are needed for the exterior list lower bound.
-/
import Lax490680Proofs.VolCore

namespace Lax490680Proofs

namespace Slots.Vol

variable {γ : ℝ} {a s v y p q x N U P R i j e k : ℕ}

theorem split (b : BlockSize γ v a q s)
    (ht : U = 2^(16*v)) (hp : P = 2^(15*v))
    (hN : N = a*R*(U+3*P))
    (total : p*a+q*x = i*N+e)
    (cores : p = j*((U-P)*R))
    (old : 4*2^(v/4)*e ≤ i*N)
    (keep : j ≤ i) (promote : 4*2^(v/4)*(i-j) ≤ i)
    (height : v^8 ≤ y) (low : 2^y ≤ k) (cap : 2*(k+1) ≤ p*a+q*x) :
    2^(v/4)*(q*x) ≤ p*a+q*x ∧ 2^(y-4*v) ≤ x := by
  have large := b.scale
  have pay : 16*2^(v/4)*(4*P) ≤ U := gain large (by omega) (by omega) ht hp
  have enough : P ≤ U := part (Nat.one_le_pow _ _ (by decide)) pay
  have eq : q*x = e + (i-j)*N + j*(4*P*R*a) := by
    have g : i*N+e = p*a+(e+(i-j)*N+j*(4*P*R*a)) := by
      calc
        _ = (i-j)*N+j*(a*R*((U-P+P)+3*P))+e := by
          rw [Nat.sub_add_cancel enough,← hN,← Nat.add_mul,Nat.sub_add_cancel keep]
        _ = _ := by rw [cores]; ring
    exact Nat.add_left_cancel (total.trans g)
  have spent : 4*2^(v/4)*(q*x) ≤ i*N+i*N+i*N := by
    have inner : 4*2^(v/4)*(4*P)*R*a ≤ N := by
      rw [hN,show a*R*(U+3*P) = (U+3*P)*R*a by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith only [pay]))
    calc
      _ = 4*2^(v/4)*e + 4*2^(v/4)*(i-j)*N+j*(4*2^(v/4)*(4*P)*R*a) := by rw [eq]; ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add old
        (Nat.mul_le_mul_right N promote)) (Nat.mul_le_mul keep inner)
  rw [Nat.mul_assoc] at spent
  have tiny : 2^(v/4)*(q*x) ≤ p*a+q*x := by omega
  refine ⟨tiny,?_⟩
  have twice : 2 ≤ 2^(v/4) := power 1 (by omega)
  have half : k ≤ p*a := by
    have := (Nat.mul_le_mul_right (q*x) twice).trans tiny
    omega
  have high : 4*v ≤ y :=
    (show 4*v ≤ v^2 by nlinarith).trans ((Nat.pow_le_pow_right (by omega) (by decide)).trans height)
  have core : p*a ≤ q*x*2^v := by
    calc
      _ ≤ j*(U*R)*a := by
        rw [cores]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
      _ = j*(P*R*a)*2^v := by rw [ht,hp,show 16*v = 15*v+v by omega,pow_add]; ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        rw [eq,show j*(4*P*R*a) = 4*(j*(P*R*a)) by ring]
        omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(4*v) by positivity)
  rw [← pow_add,Nat.sub_add_cancel high]
  apply low.trans (half.trans (core.trans _))
  rw [mul_comm q, mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_right _ (b.vertices.trans b.sites)).trans
  rw [← pow_add]
  exact power _ (by omega)

end Slots.Vol
