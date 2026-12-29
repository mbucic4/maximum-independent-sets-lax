/-
Scale comparisons used uniformly at all calls. In particular
there is no terminal depth parameter to choose by approximation.
-/
import Lax490680Proofs.SlotDepth

namespace Lax490680Proofs

namespace Nested.Numbers

variable {B C D E v w y z Z u τ : ℕ}

def binsLog (B v : ℕ) := 32*(B+1)*v

structure Large (B C D E v : ℕ) : Prop where
  pos : 10000000 ≤ v
  c : C^20 ≤ v
  exp : 4000*(E+1) ≤ v
  bc : 1000*B*C^2 ≤ v
  dc : D*C+2 ≤ v
  poly : (100000*(D+16))^2 ≤ v
  big : 1000000000*(B+1) ≤ v

def start (B C D E : ℕ) :=
  max 10000000 (max (C^20) (max (4000*(E+1)) (max (1000*B*C^2) (max (D*C+2) (max ((100000*(D+16))^2) (1000000000*(B+1)))))))

theorem large (h : start B C D E ≤ v) : Large B C D E v := by
  simp only [start,max_le_iff] at h
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨a,b,c,d,e,f,g⟩

theorem Large.up (q : Large B C D E v) (next : v ≤ w) :
    Large B C D E w := by
  cases q
  constructor <;> omega

structure Advance (B C v w : ℕ) : Prop where
  grow : C*v ≤ w
  slow : w ≤ C^2*v
  forward : v ≤ w
  big : 1000*binsLog B v ≤ w
  small : 1000*B*w ≤ v^2
  ub : w ≤ v^2
  polynomial : w^10 ≤ 2^v
  room : 4000*w^2+2000*v^2 ≤ v^10
  raise : 2*w^8 ≤ v^10
  cost : 4000*w^2 ≤ w^10

theorem advance (gr : Growth B C D E) (q : Large B C D E v)
    (low : C*v ≤ w) (top : w ≤ C^2*v) : Advance B C v w := by
  have high := gr.high
  have hi := q.pos
  have f : v ≤ w := (Nat.le_mul_of_pos_left v (by omega : 0 < C)).trans low
  have sm : 1000*B*w ≤ v^2 := by
    refine (Nat.mul_le_mul_left _ top).trans ?_
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ q.bc).trans_eq (pow_two v).symm
  have ub : w ≤ v^2 := (Nat.le_mul_of_pos_left w (by have := gr.pos; omega)).trans sm
  refine ⟨low,top,f,?_,sm,ub,?_,?_,?_,?_⟩
  · unfold binsLog
    exact (by rw [←Nat.mul_assoc,←Nat.mul_assoc]; exact Nat.mul_le_mul_right v (by omega) :
      1000*(32*(B+1)*v) ≤ C*v).trans low
  · calc
      _ ≤ (C^2*v)^10 := Nat.pow_le_pow_left top _
      _ = C^20*v^10 := by rw [mul_pow,←pow_mul]
      _ ≤ v*v^10 := Nat.mul_le_mul_right _ q.c
      _ ≤ v^16 := by
        rw [Nat.mul_comm,← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 2^v := power16 _ (by omega)
  · have le := Nat.pow_le_pow_left ub 2
    rw [←pow_mul] at le
    have a : v^2 ≤ v^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have b : v^5 ≤ v^10 := Nat.pow_le_pow_right (by omega) (by decide)
    have c := Nat.mul_le_mul_left (v^4) (show 6000 ≤ v by omega)
    rw [pow_succ v 4] at b
    change w^2 ≤ v^4 at le
    omega
  · have a : C^16 ≤ v := (Nat.pow_le_pow_right (n := C) (by omega)
      (show 16 ≤ 20 by decide)).trans q.c
    calc
      _ ≤ 2*(C^2*v)^8 := by gcongr
      _ = (2*C^16)*v^8 := by rw [mul_pow,←pow_mul,Nat.mul_assoc]
      _ ≤ v^2*v^8 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by rw [←pow_add]
  · have le : w^3 ≤ w^10 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_succ w 2,Nat.mul_comm] at le
    exact (Nat.mul_le_mul_right _ (show 4000 ≤ w by omega)).trans le

end Nested.Numbers
