import Lax490680Proofs.ProbCount
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

import Lax490680.Failures
import Lax490680.Amplification

namespace Lax490680Proofs

/-!
## Simultaneous tests on independent coordinates

Each unit draws one random permutation, which must work for all
permitted patterns at once. Count sets of h failing units directly.
-/

open MaximumTransversals.Prob MaximumTransversals.Shuffles Finset
open scoped Classical
noncomputable section
namespace Slots.Together

variable {Ω Γ S C W A J : Type}

section Failures
variable [Fintype C] [DecidableEq C] [Fintype Γ]

/-- At least h units have some failing pattern. -/
def badUnits (F : C → Γ → Prop) (h : ℕ) (g : C → Γ) : Prop :=
  h ≤ (univ.filter fun c => F c (g c)).card

/--
---
conclusion: Lax490680.Failures.bound
---
Sum over all choices of $h$ units. For a fixed choice, independence
gives the bound $p^h$.
-/
theorem badUnits_bound [Nonempty Γ] (F : C → Γ → Prop) (h : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (low : ∀ c, chance (F c) ≤ p) :
    chance (badUnits F h) ≤ (Fintype.card C * p)^h := by
  let choices := (univ : Finset C).powersetCard h
  let event := fun (I : Finset C) (g : C → Γ) => ∀ c ∈ I, F c (g c)
  have incl (g : C → Γ) (fail : badUnits F h g) : ∃ I ∈ choices, event I g := by
    obtain ⟨I,sub,size⟩ := exists_subset_card_eq fail
    exact ⟨I,mem_powersetCard.mpr ⟨subset_univ _,size⟩,fun c hc => (mem_filter.mp (sub hc)).2⟩
  have one (I : Finset C) (hi : I ∈ choices) : chance (event I) ≤ p^h := by
    let B (c : C) (π : Γ) := c ∈ I → F c π
    change chance (fun g : C → Γ => ∀ c, B c (g c)) ≤ _
    rw [all_coordinates B]
    calc
      _ ≤ ∏ c : C, if c ∈ I then p else 1 := by
        apply prod_le_prod (fun _ _ => nonneg _)
        intro c _
        by_cases hit : c ∈ I
        · rw [if_pos hit]
          exact (mono (fun g hg => hg hit)).trans (low c)
        · rw [if_neg hit]
          exact top _
      _ = p^h := by
        rw [← prod_filter]
        have eq : univ.filter (fun c => c ∈ I) = I := by ext; simp
        rw [eq,prod_const,(mem_powersetCard.mp hi).2]
  apply (mono incl).trans
  apply (join_bound choices event one).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  have size : choices.card ≤ (Fintype.card C)^h := by
    unfold choices
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  exact_mod_cast size

end Failures

section Placement

variable [Fintype Ω] [Nonempty Ω] [Fintype Γ] [Nonempty Γ]

/-- Average over a random placement. One placement works against the
whole law of subsequent erasures. -/
private theorem average (problem : Γ → Ω → Prop) (spoil : Ω → Prop) {p q : ℝ}
    (tail : chance spoil ≤ p) (hq : 0 ≤ q)
    (attempt : ∀ x, ¬spoil x → chance (fun π => problem π x) ≤ q) :
    ∃ π, chance (problem π) ≤ p + q := by
  apply fix
  rw [← perm (Equiv.prodComm Ω Γ)]
  change chance (fun x : Ω × Γ => problem x.2 x.1) ≤ _
  rw [slices (fun x π => problem π x)]
  have hn : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (∑ x, (flag (spoil x) + q)) / Fintype.card Ω := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply sum_le_sum
      intro x _
      by_cases h : spoil x
      · simp only [flag, if_pos h]
        exact (top _).trans (le_add_of_nonneg_right hq)
      · simpa [flag, h] using attempt x h
    _ = chance spoil + q := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hn.ne']
      rfl
    _ ≤ _ := add_le_add_left tail _

end Placement

/--
---
conclusion: Lax490680.Amplification.select
assumptions:
  - Lax490680.Failures.bound
---
Condition on an ordinary erasure pattern. The estimate for one schedule
is $2^{-eh}$. Multiply across schedules, include exceptional patterns
and average over the placements.
-/
theorem simultaneous {Ω Γ C S : Type} [Fintype Ω] [Nonempty Ω] [Fintype Γ] [Nonempty Γ]
    [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] {b d e h : ℕ}
    (problem : (S → C → Γ) → Ω → Prop) (spoil : Ω → Prop)
    (tail : chance spoil ≤ risk (b+1))
    (localBound : ∀ x, ¬spoil x → ∃ bad : S → C → Γ → Prop,
      (∀ s c, chance (bad s c) ≤ risk (d+e)) ∧
      ∀ π, problem π x → ∀ s, badUnits (bad s) h (π s))
    (units : Fintype.card C ≤ 2^d) (amp : b+1 ≤ e*h*Fintype.card S) :
    ∃ π, chance (problem π) ≤ risk b := by
  suffices hh : ∃ π, chance (problem π) ≤ risk (b+1) + risk (b+1) by
    obtain ⟨π, hπ⟩ := hh
    exact ⟨π, hπ.trans (risk_add le_rfl le_rfl)⟩
  apply average problem spoil tail (risk_pos _).le
  intro x ok
  obtain ⟨bad,rates,sub⟩ := localBound x ok
  have one (s : S) : chance (badUnits (bad s) h) ≤ risk (e*h) := by
    apply (Lax490680.Failures.bound _ _ (risk_pos _).le (rates s)).trans
    unfold risk
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (risk_cost units le_rfl) _
  apply (mono sub).trans
  rw [all_coordinates (fun s => badUnits (bad s) h)]
  calc
    _ ≤ ∏ _s : S, risk (e*h) := prod_le_prod (fun _ _ => nonneg _) (fun s _ => one s)
    _ = risk (e*h*Fintype.card S) := by rw [prod_const,card_univ]; exact (pow_mul _ _ _).symm
    _ ≤ _ := risk_mono amp

section Selection

variable [Fintype Ω] [Nonempty Ω] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [DecidableEq J]

/-- Every fitting loss mask is tested on the same permutation. If any
pattern fails, its unit is classified as bad before choosing a record. -/
theorem pick {name : A → J} {q : J → ℝ} {a b d e h m : ℕ}
    (schedule : W → S) (keep : W → Finset C) (fit : W → Prop)
    (M : Ω → W → C → Finset A)
    (menus : ∀ x s c, ∃ U : Finset (Finset A), U.card ≤ 2^m ∧
      ∀ w, fit w → schedule w = s → c ∈ keep w → M x w c ∈ U)
    (fail : C → Finset A → Prop) (inc : ∀ c D E, D ⊆ E → fail c D → fail c E)
    (law : ∀ c, chance (fun π => fail c (sample name q π)) ≤ risk a)
    (problem : (S → C → group name) → Ω → Prop) (spoil : Ω → Prop)
    (tail : chance spoil ≤ risk (b+1))
    (respond : ∀ x, ¬spoil x → ∀ s, ∀ I : Finset C, I.card < h →
      ∃ w, fit w ∧ schedule w = s ∧ Disjoint I (keep w) ∧
        ∀ c ∈ keep w, Fits name q (M x w c))
    (lift : ∀ π x, problem π x → ∀ w, fit w → ∃ c ∈ keep w,
      fail c (discard name (M x w c) (π (schedule w) c)))
    (units : Fintype.card C ≤ 2^d) (slack : m+(d+e) ≤ a)
    (amp : b+1 ≤ e*h*Fintype.card S) :
    ∃ π, chance (problem π) ≤ risk b := by
  apply Lax490680.Amplification.select problem spoil tail _ units amp
  intro x ok
  choose U few cover using menus x
  let V := fun s c => (U s c).filter (Fits name q)
  let bad (s : S) (c : C) (π : group name) :=
    ∃ M ∈ V s c, fail c (discard name M π)
  have rates (s : S) (c : C) : chance (bad s c) ≤ risk (d+e) := by
    let B := fun D (π : group name) => fail c (discard name D π)
    have one (D : Finset A) (hD : D ∈ V s c) : chance (B D) ≤ risk a :=
      ((mem_filter.mp hD).2.compare _ (inc c)).trans (law c)
    exact (join_bound (V s c) B one).trans
      (risk_cost ((card_filter_le _ _).trans (few s c)) slack)
  have sub : ∀ π, problem π x → ∀ s, badUnits (bad s) h (π s) := by
    intro π blocked s
    by_contra few
    let I := univ.filter (fun c => bad s c (π s c))
    have small : I.card < h := by
      apply Nat.lt_of_not_ge
      unfold badUnits at few
      convert few using 4
    obtain ⟨w, hw, hs, hd, fits⟩ := respond x ok s I small
    obtain ⟨c, hc, hb⟩ := lift π x blocked w hw
    rw [hs] at hb
    exact disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ _,M x w c,
      mem_filter.mpr ⟨cover s c w hw hs hc,fits c hc⟩,hb⟩) hc
  exact ⟨bad,rates,sub⟩

end Selection

end Slots.Together
end
