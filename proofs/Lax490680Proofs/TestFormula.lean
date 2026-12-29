/-
Small Boolean circuits for bounded-depth quantified formulas. Each
quantifier ranges over at most n fixed alternatives. Relations among
the fixed indices do not depend on the input word and cost at most
a constant per occurrence. Each level costs a factor of at most n².
-/
import Lax490680Proofs.TestInterface

namespace Lax490680Proofs

open Finset
open scoped Classical
namespace ShortClauses.Formula
open MaximumTransversals.Proximity

variable {A I : Type} {n d : ℕ}

def Small (n d : ℕ) (p : (A → Bool) → Prop) : Prop :=
  Circuit A (fun x => decide (p x)) (n^(2*d+1))

private theorem space (hn : 2 ≤ n) :
    n * (n^(2*d+1)+1) + 1 ≤ n^(2*(d+1)+1) := by
  let m := n^(2*d+1)
  have hm : 2 ≤ m := hn.trans (by
    simpa using Nat.pow_le_pow_right (n := n) (by omega) (show 1 ≤ 2*d+1 by omega))
  rw [show 2*(d+1)+1 = 2*d+1+2 by omega, pow_add n (2*d+1) 2, sq, ← mul_assoc]
  have h : n*(m+1)+1 ≤ m*n*2 := by nlinarith
  exact h.trans (Nat.mul_le_mul_left _ hn)

theorem atom (hn : 2 ≤ n) (i : A) :
    Small n d (fun x => x i = true) := by
  have h := (Lax490680.Coding.Circuit.input i).weaken (Nat.one_le_pow (2*d+1) n (by omega))
  simpa [Small] using h

theorem fixed (hn : 2 ≤ n) (P : Prop) :
    Small n d (A := A) (fun _ => P) :=
  (Lax490680.Coding.Circuit.const (decide P)).weaken (Nat.one_le_pow _ _ (by omega))

theorem pair (hn : 2 ≤ n) (op : Prop → Prop → Prop)
    {p q : (A → Bool) → Prop} (hp : Small n d p) (hq : Small n d q) :
    Small n (d+1) (fun x => op (p x) (q x)) := by
  let f : Bool → Bool → Bool := fun a b => decide (op (a = true) (b = true))
  have g := Lax490680.Coding.Circuit.gate f hp hq
  have h : n^(2*d+1)+n^(2*d+1)+1 ≤ n^(2*(d+1)+1) := by
    apply le_trans _ (space hn)
    have := Nat.mul_le_mul_right (n^(2*d+1)+1) hn
    omega
  unfold Small
  convert g.weaken h using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [f]

private theorem allCost (p : I → (A → Bool) → Prop)
    (h : ∀ i, Small n d (p i)) (s : Finset I) :
    Circuit A (fun x => decide (∀ i ∈ s, p i x)) (s.card * (n^(2*d+1)+1) + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Lax490680.Coding.Circuit.const (A := A) true)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, add_mul, one_mul]
    convert Lax490680.Coding.Circuit.gate Bool.and (h i) ih using 1
    · funext x
      simp
    · omega

private theorem anyCost (p : I → (A → Bool) → Prop)
    (h : ∀ i, Small n d (p i)) (s : Finset I) :
    Circuit A (fun x => decide (∃ i ∈ s, p i x)) (s.card * (n^(2*d+1)+1) + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Lax490680.Coding.Circuit.const (A := A) false)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, add_mul, one_mul]
    convert Lax490680.Coding.Circuit.gate Bool.or (h i) ih using 1
    · funext x
      simp
    · omega

theorem all [Fintype I] (hn : 2 ≤ n) (hi : Fintype.card I ≤ n)
    {p : I → (A → Bool) → Prop} (h : ∀ i, Small n d (p i)) :
    Small n (d+1) (fun x => ∀ i, p i x) := by
  have fit : (univ : Finset I).card * (n^(2*d+1)+1) + 1 ≤ n^(2*(d+1)+1) := by
    rw [card_univ]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) 1).trans (space hn)
  unfold Small
  convert (allCost p h univ).weaken fit using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp

theorem any [Fintype I] (hn : 2 ≤ n) (hi : Fintype.card I ≤ n)
    {p : I → (A → Bool) → Prop} (h : ∀ i, Small n d (p i)) :
    Small n (d+1) (fun x => ∃ i, p i x) := by
  have fit : (univ : Finset I).card * (n^(2*d+1)+1) + 1 ≤ n^(2*(d+1)+1) := by
    rw [card_univ]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) 1).trans (space hn)
  unfold Small
  convert (anyCost p h univ).weaken fit using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp

end ShortClauses.Formula
