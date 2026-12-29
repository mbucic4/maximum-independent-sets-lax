/-
Accounting for every exterior copy, the cost of promotion, and the two
omission quotas in one application of the return rule.
-/
import Lax490680Proofs.VolSplit

namespace Lax490680Proofs

namespace Slots.Vol

variable {v n T K H z m a x d : ℕ}

theorem amplify (fit : 32*d*(3*m) ≤ T) (small : 32*d*(K*x) ≤ a+x) :
    16*d*((T+3*m)*a+T*(K*x)) ≤ (16*d+1)*(T*(a+x)) := by
  nlinarith only [Nat.mul_le_mul_right a fit,Nat.mul_le_mul_left T small,
    Nat.zero_le (d*T*x),Nat.zero_le (T*x)]

theorem quotient (pos : 2*H < T) (eq : z = n / (T - 2*H)) :
    (T - 2*H)*z ≤ n ∧ n+1 ≤ T*(z+1) := by
  have h := Nat.mod_lt n (Nat.sub_pos_of_lt pos)
  have f := Nat.div_add_mod n (T-2*H)
  rw [← eq] at f
  refine ⟨by omega,le_trans ?_ (Nat.mul_le_mul_right (z+1) (Nat.sub_le T (2*H)))⟩
  rw [Nat.mul_succ]
  omega

end Slots.Vol

namespace Slots.FrameSize
open Vol

variable {γ : ℝ} {a s v w y y' p q x N U P R k T K z m r τ H p' x' : ℕ}

theorem fall (b : BlockSize γ v a q s)
    (child : FrameSize γ w y' N q z p' x')
    (height : v^8 ≤ y) (low : 2^y ≤ k) (high : k < 2^(y+1))
    (ht : U = 2^(16*v)) (hp : P = 2^(15*v))
    (hN : N = a*R*(U+3*P))
    (vr : 2*v ≤ r) (big : 10*v ≤ τ) (jump : 16*r ≤ w)
    (hT : T = 2^τ) (hK : K = 2^(τ+2*r))
    (hm : m = 2^(τ-10*v)) (hh : H = 2^(τ-r/2))
    (grants : 2*H < T) (target : z = k / (T-2*H))
    (total : p*a+q*x = (T+3*m)*p'*N+K*q*x')
    (cores : p = ((T-m)*p')*((U-P)*R)) :
    FrameSize γ v y a q k p x := by
  have scale := b.scale
  let D := 2^(v/4)
  let A := 2^(2*r)
  have ap : 0 < A := by unfold A; positivity
  have dp : 0 < D := by unfold D; positivity
  have loss : 16*D*(4*H) ≤ T := gain scale (by omega) (by omega) hT hh
  have send : 32*D*(4*m) ≤ T := by
    unfold D
    rw [hT,hm,show (32:ℕ) = 2^5 by decide,show (4:ℕ) = 2^2 by decide,
      ← pow_add,← pow_add,← pow_add]
    exact power _ (by omega)
  have le : m ≤ T := by nlinarith only [send,dp]
  have wide : 64*D*A ≤ 2^(w/4) := by
    unfold D A
    rw [show (64:ℕ) = 2^6 by decide,← pow_add,← pow_add]
    exact power _ (by omega)
  have prior : 64*D*(A*(q*x')) ≤ p'*N+q*x' := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ wide).trans child.outside
  have extra : q*x' ≤ D*(A*(q*x')) :=
    (Nat.le_mul_of_pos_left _ ap).trans (Nat.le_mul_of_pos_left _ dp)
  have eq : K = T*A := by rw [hK,hT,pow_add]
  have sum : p*a+q*x = (T+3*m)*(p'*N) + T*(A*(q*x')) := by rw [total,eq]; ring

  obtain ⟨floor,ceil⟩ := quotient grants target
  have size : 2*(k+1) ≤ p*a+q*x := by
    rw [sum]
    calc
      _ ≤ 2*(T*(z+1)) := Nat.mul_le_mul_left _ ceil
      _ = T*(2*(z+1)) := by ring
      _ ≤ T*(p'*N+q*x') := Nat.mul_le_mul_left _ child.cap
      _ ≤ _ := by
        rw [mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ap))
  have before : 4*D*(K*q*x') ≤ (T+3*m)*p'*N := by
    calc
      _ = T*(4*D*(A*(q*x'))) := by rw [eq]; ring
      _ ≤ (T+3*m)*(p'*N) := Nat.mul_le_mul (Nat.le_add_right _ _) (by
        rw [mul_assoc] at prior ⊢
        omega)
      _ = _ := by ring
  have delta : 4*D*((T+3*m)*p'-(T-m)*p') ≤ (T+3*m)*p' := by
    rw [← Nat.sub_mul,show T+3*m-(T-m) = 4*m by omega,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith only [send])
  obtain ⟨outside,wings⟩ := Vol.split b ht hp hN total cores before
    (Nat.mul_le_mul_right _ (by omega)) delta height low size
  refine ⟨height,low,high,size,?_,outside,wings⟩
  have old : (↑(p'*N+q*x' : ℕ) : ℝ) ≤ (1+γ+eps w)*↑(2*z : ℕ) :=
    by rw [Nat.cast_mul,Nat.cast_ofNat]; exact child.dense
  have step := eps_step (show v+8 ≤ w by omega)
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_mul]
  refine shift (m := T) (v := v) (by linarith [eps_pos w])
    (by linarith [b.small,b.slack]) (by linarith [b.positive,eps_pos v]) old ?_ ?_
  · rw [sum]
    exact amplify (d := D) (by nlinarith only [send]) (by rw [mul_assoc] at prior ⊢; omega)
  · simpa only [mul_one] using correction (R := 1) (s := z) loss
      (by omega) (show (T-2*H)*1*z ≤ k by simpa using floor)

end Slots.FrameSize
