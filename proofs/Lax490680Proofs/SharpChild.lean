/-
For each k the next call asks for just the quotient and its
successor. The new leading binary exponent has an ambiguity of one.
-/
import Lax490680Proofs.SharpRule

namespace Lax490680Proofs

namespace Nested.Numbers

variable {B C D E v w y z Z u τ k h : ℕ}

theorem target_log (kp : 0 < k) : 2^(Nat.log 2 k) ≤ k ∧ k < 2^(Nat.log 2 k + 1) :=
  ⟨Nat.pow_log_le_self _ kp.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem child_log (low : 2^y ≤ k) (high : k < 2^(y+1))
    (cap : τ ≤ y) (tp : 1 ≤ τ) (small : 2*h ≤ 2^(τ-1)) :
    let l := k/(2^τ-2*h)
    0 < l ∧ y-τ ≤ Nat.log 2 l ∧ Nat.log 2 l ≤ y-τ+1 := by
  let d := 2^τ-2*h
  let l := k/d
  have two : 2^τ = 2^(τ-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel tp]
  have dp : 0 < d := by
    unfold d
    have : 0 < (2:ℕ)^(τ-1) := by positivity
    omega
  have bot : 2^(y-τ) ≤ l := by
    refine (Nat.le_div_iff_mul_le dp).mpr ?_
    have a := Nat.mul_le_mul_left ((2:ℕ)^(y-τ)) (Nat.sub_le (2^τ) (2*h))
    rw [←pow_add,Nat.sub_add_cancel cap] at a
    exact a.trans low
  have p := lt_of_lt_of_le (Nat.pow_pos (by decide)) bot
  refine ⟨p,(Nat.le_log_iff_pow_le (by decide) p.ne').mpr bot,?_⟩
  change Nat.log 2 l ≤ y-τ+1
  by_contra! h
  have b := (mono (a := y-τ+2) h).trans (target_log p).1
  have c := (Nat.mul_le_mul b (show 2^(τ-1) ≤ d by unfold d; omega)).trans
    (Nat.div_mul_le_self k d)
  rw [←pow_add,show y-τ+2+(τ-1) = y+1 by omega] at c
  omega

def radius (B v : ℕ) := 4000*(B+1)*v
def omissions (B v τ : ℕ) := 2^(τ-radius B v/2)
def kid (B v τ k : ℕ) := k/(2^τ-2*omissions B v τ)

theorem SharpChoice.span (gr : Growth B C D E) (q : Large B C D E v)
    (pick : SharpChoice B C D E v y w τ) (level : v^10 < y)
    (low : 2^y ≤ k) (high : k < 2^(y+1)) :
    let l := kid B v τ k
    let j := Nat.log 2 l
    0 < l ∧ y-τ ≤ j ∧ j ≤ y-τ+1 ∧ j < y ∧ w^8 ≤ j ∧
      loss D E w j + 2000*v^2 ≤ loss D E v y + τ/v^4 := by
  have bp := gr.pos
  have few := pick.few
  have many := pick.many
  have hi := q.pos
  have pos : 1 ≤ v^2 := by nlinarith
  have tp : 2 ≤ τ := by omega
  have cap : 10*τ ≤ y := (Nat.mul_le_mul_right _ (show 10 ≤ 10*B by omega)).trans few
  have small : 2*omissions B v τ ≤ 2^(τ-1) := by
    have : 4 ≤ radius B v := by unfold radius; nlinarith
    unfold omissions
    rw [Nat.mul_comm,←pow_succ]
    exact mono (by omega)
  obtain ⟨pp,bot,top⟩ := child_log low high (by omega) (by omega) small
  have rise := pick.step.raise
  unfold kid
  exact ⟨pp,bot,top,by omega,by omega,pick.next _ bot top⟩

end Nested.Numbers
