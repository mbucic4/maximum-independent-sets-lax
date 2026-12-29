/-
Finite layout for many schedules on the same core positions.
A supplied family of low-intersection sets gives bin-shifting
permutations. The second part states the resulting separation of
the positions across two different schedules.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.Bins
variable {K L : ℕ} [NeZero K] [NeZero L]

/-- Consecutive bins of L residues around the circle. -/
def bucket (x : ZMod (K*L)) : ZMod K := ↑(x.val / L)

omit [NeZero L] in
lemma bucket_cast (x : ℕ) :
    bucket (↑x : ZMod (K*L)) = (↑(x/L) : ZMod K) := by
  unfold bucket
  rw [ZMod.val_natCast,Nat.mod_mul_left_div_self]
  have h := ZMod.natCast_zmod_val (↑(x/L) : ZMod K)
  rwa [ZMod.val_natCast] at h

lemma exact_step (x : ZMod (K*L)) (u : ZMod K) :
    bucket (x + (↑(L*u.val) : ZMod (K*L))) = bucket x + u := by
  calc
    _ = bucket (↑(x.val+L*u.val) : ZMod (K*L)) := by
      rw [Nat.cast_add,ZMod.natCast_zmod_val]
    _ = _ := by
      rw [bucket_cast,Nat.add_mul_div_left _ _ (NeZero.pos L),Nat.cast_add,
        ZMod.natCast_zmod_val]
      rfl

lemma short_step (x : ZMod (K*L)) {e : ℕ} (he : e < L) :
    bucket (x + (↑e : ZMod (K*L))) = bucket x ∨ bucket (x + (↑e : ZMod (K*L))) = bucket x + 1 := by
  have rep : x + ↑e = (↑(x.val+e) : ZMod (K*L)) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
  rw [rep,bucket_cast]
  have low := Nat.div_add_mod x.val L
  have hi := Nat.mod_lt x.val (NeZero.pos L)
  by_cases small : x.val % L + e < L
  · have same : (x.val + e)/L = x.val/L := by
      apply Nat.div_eq_of_lt_le <;> nlinarith [Nat.zero_le (x.val % L)]
    left
    rw [same]
    rfl
  · have next : (x.val + e)/L = x.val/L+1 := by
      apply Nat.div_eq_of_lt_le <;> nlinarith [Nat.zero_le (x.val % L)]
    right
    rw [next,Nat.cast_add,Nat.cast_one]
    rfl

variable {γ : Type} [DecidableEq γ]
abbrev Point (γ : Type) (K L : ℕ) := γ → ZMod (K*L)

def bin (s : Finset γ) (x : Point γ K L) : ZMod K :=
  bucket (∑ a ∈ s, x a)

/- Moving inside one set allows us to force a bin number. -/
def inner (s : Finset γ) (u : ZMod K) : Point γ K L :=
  fun a => if a ∈ s then (↑u.val : ZMod (K*L)) else 0

omit [NeZero K] [NeZero L] in
lemma inner_sum (s t : Finset γ) (x : Point γ K L) (u : ZMod K) :
    (∑ a ∈ t, (x + (inner s u : Point γ K L)) a) =
      (∑ a ∈ t, x a) + (↑((t ∩ s).card * u.val) : ZMod (K*L)) := by
  simp only [Pi.add_apply, inner, sum_add_distrib, sum_ite_mem,
    sum_const, nsmul_eq_mul, Nat.cast_mul]

theorem inner_own (s : Finset γ) (hs : s.card = L) (x : Point γ K L) (u : ZMod K) :
    bin s (x + inner s u) = bin s x + u := by
  unfold bin
  rw [inner_sum,inter_self,hs,exact_step]

theorem inner_other (s t : Finset γ) (small : (t ∩ s).card * K < L)
    (x : Point γ K L) (u : ZMod K) :
    bin t (x + inner s u) = bin t x ∨
    bin t (x + inner s u) = bin t x + 1 := by
  have he := lt_of_le_of_lt (Nat.mul_le_mul_left (t ∩ s).card
    (ZMod.val_lt u).le) small
  unfold bin
  rw [inner_sum]
  exact short_step _ he

theorem inner_decrease (s : Finset γ) (hs : s.card = L)
    (x : Point γ K L) (u : ZMod K) :
    bin s (x - inner s u) = bin s x - u := by
  have h := inner_own s hs (x - inner s u) u
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Bijection certifying the exact conditional law. The first
coordinate records the old bin, the second is the forced point. -/
def forceEquiv (s : Finset γ) (hs : s.card = L) (a : ZMod K) :
    Point γ K L ≃ ZMod K × {x : Point γ K L // bin s x = a} where
  toFun x := (bin s x, ⟨x - inner s (bin s x - a), by
    rw [inner_decrease s hs]; ring⟩)
  invFun z := z.2.val + inner s (z.1 - a)
  left_inv x := by dsimp; rw [sub_add_cancel]
  right_inv := by
    rintro ⟨u,⟨x,hx⟩⟩
    have hu : bin s (x + inner s (u-a)) = u := by
      rw [inner_own s hs,hx]; ring
    apply Prod.ext
    · exact hu
    · apply Subtype.ext
      dsimp
      rw [hu,add_sub_cancel_right]

theorem force_exposure (s t : Finset γ) (hs : s.card = L)
    (small : (t ∩ s).card * K < L) (x : Point γ K L) (a c : ZMod K)
    (other : bin t (forceEquiv s hs a x).2.val = c) :
    bin t x = c ∨ bin t x = c + 1 := by
  have h := inner_other s t small (x - inner s (bin s x - a)) (bin s x - a)
  change bin t (x - inner s (bin s x - a)) = c at other
  rwa [sub_add_cancel,other] at h

end MaximumTransversals.Bins
