/-
Number of terminal blocks and the exact two values. An extra block
is deliberate at multiples of the regular target so the larger value
can be supplied on the same shape.
-/
import Lax490680Proofs.VolBlock
import Lax490680Proofs.VolSplit
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Lax490680Proofs

open Finset
open scoped Classical
namespace Slots

/-- z blocks with values S and S - 1 suffice for the prescribed pair. -/
structure TerminalCount (k S z : ℕ) : Prop where
  positive : 1 ≤ S
  lo : z*(S-1) ≤ k
  hi : k+1 ≤ z*S

namespace TerminalCount
variable {k S z y : ℕ}

theorem choose (pos : 1 ≤ S) (large : S*S ≤ k) :
    TerminalCount k S (k/S+1) := by
  have high := Nat.mod_lt k pos
  have rem := Nat.div_add_mod k S
  have enough := (Nat.le_div_iff_mul_le pos).mpr large
  have reduce : k/S*(S-1) + k/S = k/S*S := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  rw [Nat.mul_comm S] at rem
  constructor
  · exact pos
  · rw [Nat.succ_mul]
    omega
  · rw [Nat.succ_mul]
    omega

theorem upper (h : TerminalCount k S z) (many : 2 ≤ S) (high : k < 2^(y+1)) :
    z ≤ 2^(y+1) :=
  ((Nat.le_mul_of_pos_right _ (show 0 < S-1 by omega)).trans h.lo).trans high.le

/-- Any numbering of z blocks works, including the extreme choices
when every block must use the same version. -/
theorem versions (h : TerminalCount k S z) (I : Type) [Fintype I] (count : Fintype.card I = z)
    (b : Bool) : ∃ f : I → Bool, (∑ i, (S-(f i).toNat)) = k+b.toNat := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have high := h.hi
  have low := h.lo
  have pos := h.positive
  have e : z*(S-1)+z = z*S := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  obtain ⟨A,_,size⟩ := exists_subset_card_eq
    (show z*S-(k+b.toNat) ≤ (univ : Finset I).card by rw [card_univ,count]; omega)
  let f (i : I) := decide (i ∈ A)
  have le (i : I) (_ : i ∈ (univ : Finset I)) : (f i).toNat ≤ S :=
    le_trans (by cases f i <;> decide : (f i).toNat ≤ 1) pos
  have val (i : I) : (f i).toNat = if i ∈ A then 1 else 0 := by
    by_cases h : i ∈ A <;> simp [h,f]
  refine ⟨f,?_⟩
  rw [sum_tsub_distrib _ le]
  simp only [val,sum_const,card_univ,Nat.nsmul_eq_mul,count,sum_ite_mem,univ_inter,size,
    Nat.mul_one]
  omega

end TerminalCount

namespace BlockSize
open Vol

variable {γ : ℝ} {a s v y p q x N U P R k S H B z : ℕ}

theorem last (b : BlockSize γ v a q s)
    (ht : U = 2^(16*v)) (hd : R = U^B)
    (hp : P = 2^(15*v)) (hh : H = 2^(8*v))
    (hN : N = a*R*(U+3*P)) (hS : S = (U-2*H)*R*s)
    (height : v^8 ≤ y) (low : 2^y ≤ k) (high : k < 2^(y+1))
    (room : 64*(B+1)*v ≤ v^2) :
    TerminalCount k S (k/S+1) ∧ k/S+1 ≤ 2^(y+1) := by
  obtain ⟨floor,cap,volume,_⟩ := b.cost ht hd hp hh hN hS
  have large := b.scale
  have two : 2 ≤ S := (power 1 (by omega)).trans floor
  have enough : S ≤ 2^(32*(B+1)*v) := (show S ≤ N by omega).trans volume
  have fit : S*S ≤ k := by
    apply (Nat.mul_le_mul enough enough).trans
    rw [← pow_add]
    apply (power _ _).trans low
    apply le_trans _ (show v^2 ≤ y from
      (Nat.pow_le_pow_right (by omega) (by decide)).trans height)
    exact le_trans (by ring_nf; omega) room
  have h := TerminalCount.choose (by omega : 1 ≤ S) fit
  exact ⟨h,h.upper two high⟩

theorem terminal (b : BlockSize γ v a q s)
    (ht : U = 2^(16*v)) (hd : R = U^B)
    (hp : P = 2^(15*v)) (hh : H = 2^(8*v))
    (hN : N = a*R*(U+3*P)) (hS : S = (U-2*H)*R*s)
    (height : v^8 ≤ y) (low : 2^y ≤ k) (high : k < 2^(y+1))
    (tc : TerminalCount k S z) (total : p*a+q*x = z*N)
    (cores : p = z*((U-P)*R)) :
    FrameSize γ v y a q k p x := by
  obtain ⟨floor,cap,_,dense⟩ := b.cost ht hd hp hh hN hS
  have large := b.scale
  have size : 2*(k+1) ≤ p*a+q*x := by
    rw [total]
    exact (Nat.mul_le_mul_left 2 tc.hi).trans
      ((mul_left_comm 2 z S).le.trans (Nat.mul_le_mul_left _ cap))
  obtain ⟨outside,wings⟩ := Vol.split (e := 0) b ht hp hN
    (by simpa using total) cores (by simp) le_rfl (by simp) height low size
  refine ⟨height,low,high,size,?_,outside,wings⟩
  have payment : 16*2^(v/4) ≤ S := by
    rw [show (16:ℕ) = 2^4 by decide, ← pow_add]
    exact (power _ (by omega)).trans floor
  have bound : z*S ≤ k+z := by
    have := tc.lo
    rwa [show z*S = z*(S-1)+z by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel tc.positive],
      Nat.add_le_add_iff_right]
  have old : (N : ℝ) ≤ (1+γ-eps v/2)*↑(2*S : ℕ) := by push_cast; exact dense
  rw [← Nat.cast_ofNat (n := 2),← Nat.cast_mul,total]
  refine shift (m := z) (v := v) (by linarith [eps_pos v])
    (by linarith [b.small,b.slack]) (by linarith [b.positive,eps_pos v]) old ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · nlinarith only [Nat.mul_le_mul_right z payment,Nat.mul_le_mul_left (16*2^(v/4)) bound]

end BlockSize
end Slots
