import Lax490680Proofs.ProbCount
import Lax490680Proofs.Avoidance

import Lax490680.Survival

namespace Lax490680Proofs

/-!
## Exact attainable size and transversals from fixed-list erasures

At the last level pin the entire object containing each prescribed vertex.
An object may be an unopened block, including all its copies, or a single
exterior copy. One does not need additional erasures inside unopened blocks.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Shuffles

/--
---
conclusion: Lax490680.Survival.survive
---
Forbid all blocks meeting a proposed small transversal. The probability
of erasing them exceeds the exceptional probability. The resulting
independent set avoids the transversal. Applying this also to the empty
set gives attainment.
-/
theorem random_to_fixed {V Ω A : Type} [Fintype V] [Fintype Ω] [DecidableEq A]
    {G : SimpleGraph V} {k e r : ℕ} {h : ℝ} (block : V → A)
    (erased : Ω → Finset A) (bad : Ω → Prop)
    (rare : chance bad ≤ risk e)
    (cover : ∀ W : Finset A, (W.card : ℝ) < h →
      risk r ^ W.card ≤ chance (fun x => W ⊆ erased x))
    (score : r * h ≤ e) (hr : 0 < r) (hh : 0 < h)
    (lift : ∀ x, ¬bad x → ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ I.card = k ∧
      ∀ v ∈ I, block v ∉ erased x)
    (cap : G.indepNum ≤ k) :
    G.indepNum = k ∧ ∀ P, HitsMax G P → h ≤ P.card := by
  classical
  have avoid (P : Finset V) (small : (P.card : ℝ) < h) : Realizes G k P := by
    let W := P.image block
    have hw : (W.card : ℝ) < h := lt_of_le_of_lt (Nat.cast_le.mpr card_image_le) small
    have budget : r * W.card < e := by
      have hlt := (mul_lt_mul_of_pos_left hw
        (show 0 < (r : ℝ) by exact_mod_cast hr)).trans_le score
      exact_mod_cast hlt
    have strict : risk e < risk r ^ W.card := by
      apply lt_of_le_of_lt (risk_mono (Nat.succ_le_of_lt budget))
      unfold risk
      rw [pow_succ, ← pow_mul]
      exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
    have ok : ∃ x, W ⊆ erased x ∧ ¬ bad x := by
      by_contra! no
      exact strict.not_ge ((cover W hw).trans ((mono no).trans rare))
    obtain ⟨x,hit,good⟩ := ok
    obtain ⟨I,hi,hs,clean⟩ := lift x good
    exact ⟨I,hi,hs,disjoint_left.mpr fun v hv hp =>
      clean v hv (hit (mem_image_of_mem block hp))⟩
  obtain ⟨I,hi,hs,_⟩ := avoid ∅ (by simpa using hh)
  have he : G.indepNum = k := cap.antisymm (hs ▸ hi.card_le_indepNum)
  refine ⟨he, fun P hp => ?_⟩
  by_contra! small
  obtain ⟨J,hj,sz,hd⟩ := avoid P small
  exact hp J hj (sz.trans he.symm) hd

variable {V A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]
    {name : A → J} {q : J → ℝ} {e r : ℕ} {h : ℝ} {fail : Finset A → Prop}

/-- The vertex-to-object map need not be injective. -/
theorem hits [Fintype V] {G : SimpleGraph V} {target : ℕ}
    (atomOf : V → A)
    (law : chance (fun π => fail (sample name q π)) ≤ risk e)
    (rates : ∀ j, 2 * risk r ≤ q j ∧ q j ≤ 1)
    (height : ∀ j, h ≤ risk r * (fibre name j).card)
    (score : r * h ≤ e) (hr : 0 < r) (hh : 0 < h)
    (lift : ∀ D, ¬fail D → ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ I.card = target ∧
      ∀ v ∈ I, atomOf v ∉ D)
    (cap : G.indepNum ≤ target) :
    G.indepNum = target ∧ ∀ pins, HitsMax G pins → h ≤ pins.card := by
  apply Lax490680.Survival.survive atomOf (sample name q) (fun π => fail (sample name q π))
    law _ score hr hh (fun π => lift _) cap
  intro W small
  refine contains name q (fun j => (rates j).2) W (risk_pos r).le ?_
  intro j
  have hq := mul_le_mul_of_nonneg_right (rates j).1
    (Nat.cast_nonneg (α := ℝ) (fibre name j).card)
  linarith [small.le.trans (height j)]

end MaximumTransversals.Prob
end
