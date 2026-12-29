import Lax490680Proofs.ProbCount

namespace Lax490680Proofs

/-!
## Simultaneous spoils on disjoint lists

Composing the conditional bounds twice gives the joint tail even when
the new lists cut across all the old lists. No independence assumption
on the spoiled-list indicators is needed.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Shuffles

variable {O N Ω X : Type} [Fintype O] [DecidableEq N]

def spoiled (name : O → N) (p : N → ℝ) (J : ℕ) (F : O → Ω → Prop) (j : N) :=
  Many (fibre name j) F ((p j + 2/J) * (fibre name j).card)

def excess [Fintype N] (name : O → N) (p : N → ℝ) (J : ℕ) (F : O → Ω → Prop)
    (h : ℕ) := Many univ (spoiled name p J F) h

/-- At least h lists spoiled. The list count costs d bits per named
list, leaving e bits per named list from the initial score. -/
theorem spoil_tail [Fintype X] [Fintype Ω] [Nonempty Ω] [Fintype N]
    (Z : Ω → Finset X) (name : O → N) (p : N → ℝ) (F : O → Ω → Prop)
    (B : O → Finset X) {J score h d e b : ℕ}
    (hj : 0 < J) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (each : ∀ o, Rare Z (B o) (F o) (p (name o)))
    (apart : ∀ o o', o' ≠ o → Disjoint (B o') (B o))
    (length : ∀ j, J^2 * score ≤ (fibre name j).card)
    (lists : Fintype.card N ≤ 2^d) (slack : d+e ≤ score)
    (cost : b ≤ e*h) :
    chance (excess name p J F h) ≤ risk b := by
  classical
  let V := fun j => (fibre name j).biUnion B
  have one (j : N) : Rare Z (V j) (spoiled name p J F j) (risk score) := by
    refine rare_tail hj (hp j).1 (hp j).2 (B := B) ?_ ?_ ?_ (length j)
    · intro o ho
      have hn := (mem_filter.mp ho).2
      rw [← hn]
      exact each o
    · exact fun o ho => subset_biUnion_of_mem B ho
    · exact fun o _ o' _ => apart o o'
  have sep (i j : N) (ne : j ≠ i) : Disjoint (V j) (V i) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨o, ho, he⟩ := mem_biUnion.mp hx
    obtain ⟨o', ho', he'⟩ := mem_biUnion.mp hy
    have hu : o ≠ o' := by
      intro eq
      subst o'
      exact ne ((mem_filter.mp ho).2.symm.trans (mem_filter.mp ho').2)
    exact disjoint_left.mp (apart o' o hu) he he'
  have hcount := rare_fault (S := univ) (U := univ) h (risk_pos score).le (fun j _ => one j)
    (fun j _ => subset_univ _) (fun i _ j _ => sep i j)
  apply hcount.upper.trans
  rw [card_univ]
  apply le_trans _ (risk_mono cost)
  unfold risk
  rw [pow_mul _ e h]
  exact pow_le_pow_left₀ (by positivity) (risk_cost lists slack) _

/-- Any event with fewer than h spoiled lists turns into at most h
prescribed omissions under any single schedule's holder map. -/
theorem force_spoils [Fintype N] {C : Type} [DecidableEq C]
    (name : O → N) (p : N → ℝ) (F : O → Ω → Prop) {J h : ℕ}
    (holder : N → C) (x : Ω) (ok : ¬excess name p J F h x) :
    ∃ E : Finset C, E.card ≤ h ∧ ∀ j, holder j ∉ E →
      (( (fibre name j).filter (fun o => F o x)).card : ℝ) ≤
        (p j + 2/J) * (fibre name j).card := by
  let L := univ.filter (fun j => spoiled name p J F j x)
  have hc : L.card < h := by
    have hl : (L.card : ℝ) < h := lt_of_not_ge ok
    exact_mod_cast hl
  refine ⟨L.image holder, card_image_le.trans hc.le, ?_⟩
  intro j hj
  exact le_of_not_ge (fun h => hj (mem_image_of_mem holder
    (show j ∈ L from mem_filter.mpr ⟨mem_univ _, h⟩)))

end MaximumTransversals.Prob
end
