/-
Concrete, uniform size bounds. Circuits for all senders together
take at most S² gates. We use the least m ≥ 10 for this budget,
a prime between 100m² and 200m², and degree bound 5m².
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lax490680Proofs

namespace ShortClauses.ExactLine

variable {S m q : ℕ}

def L (S : ℕ) := Nat.log 2 S + 2

structure Scale (S m q : ℕ) : Prop where
  size : 2 ≤ S
  side : 10 ≤ m
  room : 10*S^2 ≤ m^m
  first : ∀ l, 10 ≤ l → l < m → l^l < 10*S^2
  lower : 100*m^2 < q
  upper : q ≤ 200*m^2

theorem parameters (hs : 2 ≤ S) :
    ∃ (m : ℕ) (F : Type) (_ : Field F) (_ : Fintype F), Scale S m (Fintype.card F) := by
  let ok (m : ℕ) := 10 ≤ m ∧ 10*S^2 ≤ m^m
  have pick : ∃ m, ok m := by
    refine ⟨10+10*S^2,Nat.le_add_right _ _,?_⟩
    exact (Nat.le_add_left _ _).trans (Nat.le_self_pow (by omega) _)
  let m := Nat.find pick
  have side : 10 ≤ m := (Nat.find_spec pick).1
  obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (100*m^2) (by positivity)
  have : Fact (Nat.Prime q) := ⟨hq⟩
  refine ⟨m,ZMod q,inferInstance,inferInstance,?_⟩
  rw [ZMod.card]
  exact ⟨hs,side,(Nat.find_spec pick).2,
    fun l hl h => lt_of_not_ge (fun e => Nat.find_min pick h ⟨hl,e⟩),lo,by omega⟩

namespace Scale

theorem large (p : Scale S m q) : 4096 ≤ q := by
  nlinarith only [p.lower,p.side]

private theorem budget (hs : 2 ≤ S) : 10*S^2 ≤ S^6 := by
  rw [show (6:ℕ) = 4+2 by decide,pow_add]
  exact Nat.mul_le_mul_right _ ((show 10 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hs _))

theorem power (p : Scale S m q) : m^m ≤ S^34 := by
  rcases p.side.eq_or_lt with h|h
  · rw [← h]
    exact (show 10^10 ≤ (2:ℕ)^34 by decide).trans (Nat.pow_le_pow_left p.size _)
  let r := m-1
  have hr : 10 ≤ r := by omega
  have prev := (p.first r hr (by omega)).le.trans (budget p.size)
  have a : m ≤ r*r := by
    have := Nat.mul_le_mul_left r (show 2 ≤ r by omega)
    omega
  have b : m ≤ r*2 := by omega
  have c : m^m ≤ (r^r)^4 := by
    apply (Nat.pow_le_pow_left a m).trans
    apply (Nat.pow_le_pow_right (show 0 < r*r by positivity) b).trans
    rw [← pow_two,← pow_mul,← pow_mul]
    ring_nf
    exact le_rfl
  refine c.trans ((Nat.pow_le_pow_left prev _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by have := p.size; omega) (by decide)

theorem ambient (p : Scale S m q) : q^m ≤ S^170 := by
  have h : q ≤ m^5 := by
    rw [show (5:ℕ) = 3+2 by decide,pow_add]
    exact p.upper.trans (Nat.mul_le_mul_right _
      ((show 200 ≤ 10^3 by decide).trans (Nat.pow_le_pow_left p.side _)))
  calc
    q^m ≤ (m^5)^m := Nat.pow_le_pow_left h _
    _ = (m^m)^5 := by rw [← pow_mul,mul_comm 5, pow_mul]
    _ ≤ (S^34)^5 := Nat.pow_le_pow_left p.power _
    _ = S^170 := by rw [← pow_mul]

theorem field (p : Scale S m q) : q ≤ L S ^ 11 := by
  have l : 3 ≤ L S := by
    have := Nat.log_pos (by decide : 1 < 2) p.size
    unfold L
    omega
  have h : m ≤ L S ^ 3 := by
    have step : 9*L S ≤ L S ^ 3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 2)
    apply le_trans _ step
    rcases p.side.eq_or_lt with e|e
    · omega
    let r := m-1
    have hr : 10 ≤ r := by omega
    have prev := (p.first r hr (by omega)).le.trans (budget p.size)
    have h : 2^r ≤ (2:ℕ)^((Nat.log 2 S + 1)*6) := by
      rw [pow_mul]
      exact ((Nat.pow_le_pow_left (by omega : 2 ≤ r) _).trans prev).trans
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S).le _)
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) h
    rw [Nat.log_pow (by decide : 1 < 2)] at this
    unfold L
    omega
  rw [show (11:ℕ) = 5+3*2 by decide,pow_add,pow_mul]
  exact p.upper.trans (Nat.mul_le_mul
    ((show 200 ≤ 3^5 by decide).trans (Nat.pow_le_pow_left l _)) (Nat.pow_le_pow_left h _))

theorem gap (p : Scale S m q) : 4096*(4*q^39+1) ≤ L S ^ 451 := by
  have hq := p.large
  have big : 1 ≤ q^39 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ q*(q*q^39) := Nat.mul_le_mul hq (by
      have := Nat.mul_le_mul_right (q^39) (show 5 ≤ q by omega)
      omega)
    _ = q^41 := by rw [pow_succ' q 40,pow_succ' q 39]
    _ ≤ (L S^11)^41 := Nat.pow_le_pow_left p.field _
    _ = _ := by rw [← pow_mul]

end Scale
end ShortClauses.ExactLine
