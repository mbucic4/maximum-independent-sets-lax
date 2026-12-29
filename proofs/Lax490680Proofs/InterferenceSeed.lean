/-
No field assumption for the initial augmented atom. Bertrand's theorem
supplies a prime between h^3 and 2h^3, and the finite quadratic array
construction gives order and value with explicit estimates. The choice
of h can be made before every other scale parameter.
-/
import Lax490680Proofs.InterferenceAtom
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

import Lax490680.Seed

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.Interference.Adjustment

set_option exponentiation.threshold 1100 in
/-- A direct polynomial comparison for every h from a fixed threshold. -/
theorem growth (h : ℕ) (large : 1024 ≤ h) : 4*h^40 ≤ 2^h := by
  induction h, large using Nat.le_induction with
  | base =>
    rw [show (1024:ℕ) = 2^10 by decide,show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ h le ih =>
    have step : 1024*(h+1) ≤ 1025*h := by omega
    have tiny : 1025^40 ≤ 2*(1024:ℕ)^40 := by norm_num
    have next : (h+1)^40 ≤ 2*h^40 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (1024:ℕ)^40 by positivity)
      rw [← mul_pow]
      apply (Nat.pow_le_pow_left step 40).trans
      rw [mul_pow]
      exact (Nat.mul_le_mul_right _ tiny).trans_eq (by ring)
    rw [pow_succ 2 h]
    omega

def seedOrder (w h : ℕ) := 2*w^3 + 2*(h^2+1)*w^2 + h+1
def seedValue (w : ℕ) := w^3+w+1

theorem seed_bounds {w h : ℕ} (big : 1024 ≤ h) (lo : h^3 < w) (hi : w ≤ 2*h^3) :
    let q := seedOrder w h
    let s := seedValue w
    4 ≤ q ∧ q ≤ h^10 ∧ 4*q^4 ≤ 2^h ∧ 2*s ≤ q ∧ h*q ≤ 2*(h+3)*s := by
  dsimp only [seedOrder,seedValue]
  have p : 0 < h := by omega
  have hp : h ≤ h^3 := by simpa using Nat.pow_le_pow_right p (show 1 ≤ 3 by decide)
  have wp : 0 < w := by omega
  have wp2 : w ≤ w^2 := by simpa using Nat.pow_le_pow_right wp (show 1 ≤ 2 by decide)
  have wp3 : w ≤ w^3 := by simpa using Nat.pow_le_pow_right wp (show 1 ≤ 3 by decide)
  have high : 2*w^3 + 2*(h^2+1)*w^2 + h+1 ≤ h^10 := by
    have h2 : h^2 + 1 ≤ 2*h^3 := by
      have := Nat.pow_le_pow_right p (show 2 ≤ 3 by decide)
      omega
    have a := Nat.pow_le_pow_left hi 3
    have b := Nat.mul_le_mul h2 (Nat.pow_le_pow_left hi 2)
    have c := Nat.pow_le_pow_right p (show 3 ≤ 9 by decide)
    have d := Nat.mul_le_mul_right (h^9) big
    nlinarith
  refine ⟨by omega,high,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left high 4)).trans
      (by rw [← pow_mul]; exact growth h big)
  · have := Nat.le_mul_of_pos_left (w^2) (show 0 < h^2+1 by omega)
    nlinarith
  · have term : h*(h^2+1) ≤ 2*w := by nlinarith
    have one := Nat.mul_le_mul_right (w^2) term
    have two : h*(h+1) ≤ 2*w := by
      have : h ≤ h^2 := by simpa using Nat.pow_le_pow_right p (show 1 ≤ 2 by decide)
      nlinarith
    nlinarith

theorem augmented (h : ℕ) (big : 1024 ≤ h) :
    ∃ (q s : ℕ) (Γ : SimpleGraph (Fin q)) (C : Finset (Fin q)),
      Options Γ C h s ∧ Γ.indepNum = s ∧ C.card = h+1 ∧
      4 ≤ q ∧ q ≤ h^10 ∧ 4*q^4 ≤ 2^h ∧ 2*s ≤ q ∧ h*q ≤ 2*(h+3)*s := by
  classical
  have positive : 0 < h := by omega
  obtain ⟨w,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (h^3) (by positivity)
  have : Fact (Nat.Prime w) := ⟨prime⟩
  let E := Fin (h*h+1)
  have enough : h*h < Fintype.card E := by rw [Fintype.card_fin]; omega
  have fit : Fintype.card E ≤ Fintype.card (ZMod w) := by
    rw [Fintype.card_fin,ZMod.card]
    have := Nat.pow_le_pow_right positive (show 2 ≤ 3 by decide)
    rw [← sq]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fit
  let V := Seed.Vertex (ZMod w × ZMod w × ZMod w) E (ZMod w) (ZMod w)
  let H : SimpleGraph V := Seed.G (Seed.arrays e)
  have count : seedOrder w h = Fintype.card V + h + 1 := by
    rw [Seed.order,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    unfold seedOrder
    ring
  have live : ∀ D, D.card ≤ h → Realizes H H.indepNum D :=
    Base.seed_tolerance enough e e.injective
  obtain ⟨Γ,C,ok,size⟩ := enlarge_fin H live count
  obtain ⟨_,_,_,a,b⟩ := Seed.finite_seed enough e e.injective ∅ (by simp)
  have val : H.indepNum + 1 = seedValue w := by
    rw [ZMod.card] at b
    exact congrArg (· + 1) (a.symm.trans b)
  rw [val] at ok
  exact ⟨_,_,Γ,C,ok,ok.value,size,seed_bounds big lo hi⟩

/--
---
conclusion: Lax490680.Seed.seed
---
Arrange a matching in arrays using quadratic polynomials over a prime
field. Two distinct triples agree at most twice. Choose an array avoiding
the deleted positions and append a clique of order $h+1$.
-/
theorem flexible_seed (h : ℕ) (big : 1024 ≤ h) :
    ∃ (q s : ℕ) (Γ : SimpleGraph (Fin q)) (C : Finset (Fin q)),
      Lax490680.Seed.Flexible Γ C h s ∧ Γ.indepNum = s ∧ C.card = h+1 ∧
      4 ≤ q ∧ q ≤ h^10 ∧ 4*q^4 ≤ 2^h ∧ 2*s ≤ q ∧ h*q ≤ 2*(h+3)*s := by
  obtain ⟨q,s,G,C,o,size,rest⟩ := augmented h big
  exact ⟨q,s,G,C,⟨o.off,o.full,o.reduced⟩,size,rest⟩

theorem seed_options (h : ℕ) (big : 1024 ≤ h) :
    ∃ (q s : ℕ) (Γ : SimpleGraph (Fin q)) (C : Finset (Fin q)),
      Options Γ C h s ∧ Γ.indepNum = s ∧ C.card = h+1 ∧
      4 ≤ q ∧ q ≤ h^10 ∧ 4*q^4 ≤ 2^h ∧ 2*s ≤ q ∧ h*q ≤ 2*(h+3)*s := by
  obtain ⟨q,s,G,C,⟨off,full,less⟩,size,rest⟩ := Lax490680.Seed.seed h big
  exact ⟨q,s,G,C,⟨fun _ ind => ind.card_le_indepNum.trans_eq size,off,full,less⟩,size,rest⟩

end MaximumTransversals.Interference.Adjustment
