/-
Transfer from any eventual family of the prescribed exact targets to all
positive targets and every larger order. The only graph construction
imported here is the complete join with padding.
-/
import Lax490680Proofs.Copies

import Lax490680.Padding

namespace Lax490680Proofs

open Finset
open scoped Classical
namespace Nested
open MaximumTransversals

/-- A graph with enough density and a uniform hitting fraction. -/
def Unpadded (c β : ℝ) (k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    c * Fintype.card V ≤ k ∧ G.indepNum = k ∧
      ∀ P, HitsMax G P → β * Fintype.card V ≤ (P.card : ℝ)

/-- The target statement for a prescribed order N and optimum k. -/
def Exact (δ : ℝ) (N k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = N ∧ G.indepNum = k ∧ ∀ P, HitsMax G P → δ*N ≤ P.card

variable {c β δ : ℝ} {k N : ℕ}

/--
---
conclusion: Lax490680.Padding.pad
---
Take as many copies as fit, join different copies completely and make the
remaining vertices universal. Any transversal must hit the maximum sets
in every copy, and the copies account for at least half the vertices.
-/
theorem Unpadded.pad (a : Unpadded c β k) (hc : 0 < c) (hb : 0 ≤ β)
    (hk : 1 ≤ k) (room : (k : ℝ) ≤ c*N) : Exact (β/2) N k := by
  obtain ⟨V,fi,G,low,rfl,strong⟩ := a
  obtain ⟨J,hJ⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have size := hJ.card_eq
  have inhabited : Nonempty V :=
    Fintype.card_pos_iff.mp (by have := card_le_univ J; omega)
  have fit : Fintype.card V ≤ N := by
    exact_mod_cast le_of_mul_le_mul_left (low.trans room) hc
  exact Copies.extend_order G hk N fit β hb strong

/-- The edgeless k-vertex graph handles each bounded optimum. -/
theorem small_graph (hc : c ≤ 1) (tiny : β*k ≤ 1) : Unpadded c β k := by
  let G : SimpleGraph (Fin k) := ⊥
  have full : G.IsIndepSet (↑(univ : Finset (Fin k)) : Set (Fin k)) :=
    fun _ _ _ _ _ e => e
  have order : (univ : Finset (Fin k)).card = k := by simp
  have value : G.indepNum = k := by
    obtain ⟨I,hI⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
    exact le_antisymm (hI.card_eq.symm.le.trans ((card_le_univ I).trans (Fintype.card_fin k).le))
      (order.symm.le.trans full.card_le_indepNum)
  refine ⟨Fin k,inferInstance,G,?_,value,?_⟩
  · rw [Fintype.card_fin]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hc
  · intro P hit
    rw [Fintype.card_fin]
    have ne : P ≠ ∅ := by
      intro eq
      exact hit _ full (order.trans value.symm) (by simp [eq])
    exact tiny.trans (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ne))

end Nested
