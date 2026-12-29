import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals

section Avoidance

variable {V Ω : Type*} [Fintype V] [Fintype Ω]

/-- Successful realizations against a specified set of pinned vertices. -/
def Realizes (G : SimpleGraph V) (size : ℕ) (pins : Finset V) : Prop :=
  ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ I.card = size ∧ Disjoint I pins

/-- All independent sets of maximum cardinality are meant. -/
def HitsMax (G : SimpleGraph V) (pins : Finset V) : Prop :=
  ∀ I : Finset V, G.IsIndepSet (↑I : Set V) → I.card = G.indepNum → ¬ Disjoint I pins

end Avoidance
end MaximumTransversals
