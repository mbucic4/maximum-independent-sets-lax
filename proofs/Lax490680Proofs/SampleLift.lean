import Lax490680Proofs.SampleZone

namespace Lax490680Proofs

/-! The quantitative invariant for a stock and its one-step exposure. -/

open Finset ShortClauses MaximumTransversals.Prob
open scoped Classical
noncomputable section
namespace Slots

variable {B v₀ i v w y Z : ℕ} {A U D : Type} [Fintype A]

def Law (bad : Finset A → Prop) (B v₀ v : ℕ) : Prop :=
  Reliable bad (p (2*B) v₀ / 4) (p B v)

theorem Law.seed (A : Type) [Fintype A] (hb : 1 ≤ B) (size : Fintype.card A ≤ 2^(v₀/10)) :
    Law (fun E : Finset A => E.Nonempty) B v₀ v₀ := by
  intro Ω X _ Z U B' E each sub _
  have small : (Fintype.card A : ℝ) * p (2*B) v₀ ≤ p B v₀ := by
    apply risk_cost size
    have := Nat.mul_le_mul_right v₀ hb
    nlinarith [Nat.div_le_self v₀ 10]
  have step := Rare.join univ (fun a x => a ∈ E x)
    (fun a _ => (each a).extend (sub a))
  rw [card_univ] at step
  apply (step.relax (show (Fintype.card A : ℝ) * (p (2*B) v₀ / 4) ≤ p B v₀ by
    have hp : 0 < p B v₀ := risk_pos _
    linarith)).equiv
  intro x
  simp [Finset.Nonempty]

def testCost (v : ℕ) := v * 2^(8*v-3)

private theorem big_pow {n : ℕ} (h : 256 ≤ n) : n^20 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have step := Nat.pow_le_pow_left (show 64*(n+1) ≤ 65*n by omega) 20
    rw [mul_pow, mul_pow] at step
    have le : (n+1)^20 ≤ 2*n^20 := by omega
    rw [pow_succ (2:ℕ) n]
    omega

theorem fault_margin (hv : 256 ≤ v) (hb : B ≤ v) (grow : w ≤ v^2) :
    risk (testCost v) ≤ risk (100*B*w + 4) := by
  unfold testCost
  apply block_margin (by omega) grow
  calc
    _ ≤ 104 * v^2 := by nlinarith
    _ ≤ v^2 * v^2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = v^4 := by ring
    _ ≤ v^20 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ 2^v := big_pow hv
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable [Fintype U] [Fintype D] {bad : Finset A → Prop}

theorem growth_risk (hv : 256 ≤ v) (hb : 1 ≤ B)
    (units : Fintype.card U = 2^(16*v)) (copies : Fintype.card D = Fintype.card U ^ B) :
    (Fintype.card U * (Fintype.card (D × Label) * p B v))^(2^(8*v-3)) ≤ risk (testCost v) := by
  unfold testCost p risk
  rw [pow_mul _ v (2^(8*v-3))]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc, ← Nat.cast_mul]
  apply risk_cost (d := 16*v+16*v*B+2)
  · rw [Fintype.card_prod,copies,units,show Fintype.card Label = 2^2 by decide,
      ← pow_mul,← mul_assoc,← pow_add,← pow_add]
  · have := Nat.mul_le_mul_right v hb
    nlinarith

theorem Law.advance (law : Law bad B v₀ v) (V : U → Prop) (D : Type) [Fintype D]
    (hv : 256 ≤ v) (hb : 1 ≤ B) (small : B ≤ v) (grow : w ≤ v^2)
    (units : Fintype.card U = 2^(16*v)) (copies : Fintype.card D = Fintype.card U ^ B) :
    Law (faulty V D (2^(8*v-3)) bad) B v₀ w :=
  rising V D _ law (risk_pos _).le
    ((growth_risk hv hb units copies).trans ((fault_margin hv small grow).trans
      (risk_mono (Nat.le_add_right _ _))))

theorem Law.expose (law : Law bad B v₀ v) (V : U → Prop) (D : Type) [Fintype D]
    (hv : 256 ≤ v) (hb : 1 ≤ B)
    (units : Fintype.card U = 2^(16*v)) (copies : Fintype.card D = Fintype.card U ^ B) :
    Stable (exposed V D (2^(8*v-3)) bad) (p B v) (exRate B v₀ i) (risk (testCost v)) :=
  exposure V D _ (Reliable.relax law (t_range _ _ _).2.1 le_rfl) (risk_pos _).le
    (growth_risk hv hb units copies)

end Slots
end
