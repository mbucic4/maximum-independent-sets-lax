/-
Order of a growing block, including all four labels of the senders.
-/
import Lax490680Proofs.VolCore

namespace Lax490680Proofs

namespace Slots.BlockSize
open Vol

variable {γ : ℝ} {a s v w N S U R H P q B : ℕ}

theorem cost (b : BlockSize γ v a q s)
    (ht : U = 2^(16*v)) (hd : R = U^B)
    (hp : P = 2^(15*v)) (hh : H = 2^(8*v))
    (hN : N = a*R*(U+3*P)) (hS : S = (U-2*H)*R*s) :
    2^v ≤ S ∧ 2*S ≤ N ∧ N ≤ 2^(32*(B+1)*v) ∧ (N:ℝ) ≤ (1+γ-eps v/2)*(2*S) := by
  have large := b.scale
  have enough : 2^v+2*H ≤ U := by
    rw [ht,hh]
    have low := power v (show v ≤ 8*v by omega)
    have cap := power (8*v+2) (show 8*v+2 ≤ 16*v by omega)
    rw [pow_add] at cap
    omega
  have rp : 1 ≤ R := hd.symm ▸ Nat.one_le_pow _ _ (by rw [ht]; positivity)
  have pay : 16*2^(v/4)*(4*P) ≤ U := gain large (by omega) (by omega) ht hp
  have miss : 16*2^(v/4)*(4*H) ≤ U := gain large (by omega) (by omega) ht hh
  refine ⟨?_,?_,hN.trans_le (blob large ht hd hp b.sites),?_⟩
  · rw [hS]
    exact (show 2^v ≤ U-2*H by omega).trans
      ((Nat.le_mul_of_pos_right _ rp).trans (Nat.le_mul_of_pos_right _ (by have := b.abundant; omega)))
  · rw [hS,hN,show 2*((U-2*H)*R*s) = 2*s*R*(U-2*H) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ b.cap) (by omega)
  · have old : (a : ℝ) ≤ (1+γ-eps v)*↑(2*s : ℕ) := by push_cast; exact b.dense
    rw [← Nat.cast_ofNat (n := 2),← Nat.cast_mul]
    refine shift (m := U*R) (v := v) (by linarith)
      (by linarith [b.small,eps_pos v]) (by linarith [b.slack,b.positive]) old ?_
      (correction miss (by rw [← two_mul]; exact (Nat.le_add_left _ _).trans enough) hS.ge)
    calc
      _ = 16*2^(v/4)*(U*R*a)+16*2^(v/4)*(3*P)*R*a := by rw [hN]; ring
      _ ≤ 16*2^(v/4)*(U*R*a)+U*R*a := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_left _ (show 3*P ≤ 4*P by omega)).trans pay))) _
      _ = _ := by ring

theorem next (b : BlockSize γ v a q s)
    (ht : U = 2^(16*v)) (hd : R = U^B)
    (hp : P = 2^(15*v)) (hh : H = 2^(8*v))
    (hN : N = a*R*(U+3*P)) (hS : S = (U-2*H)*R*s)
    (jump : 320*(B+1)*v ≤ w) :
    BlockSize γ w N q S := by
  obtain ⟨hi,cap,low,dense⟩ := b.cost ht hd hp hh hN hS
  have large := b.scale
  have gap : v+8 ≤ w := by nlinarith
  have step := eps_step gap
  have more : a ≤ S := b.sites.trans ((power _ (by omega)).trans hi)
  refine ⟨b.small,by linarith [b.slack,eps_pos w],by omega,b.colors,
    b.vertices.trans (by omega),low.trans (power _ ?_),
    b.abundant.trans ((show s ≤ a by have := b.cap; omega).trans more),cap,?_⟩
  · rw [show 320*(B+1)*v = 10*(32*(B+1)*v) by ring] at jump
    omega
  · exact dense.trans (mul_le_mul_of_nonneg_right (by linarith [eps_pos w]) (by positivity))

end Slots.BlockSize
