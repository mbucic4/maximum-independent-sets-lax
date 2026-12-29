import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic

/-!
---
title: Transversals of maximum independent sets
type: definition
---
A set of vertices is a transversal if it meets every independent set of
size $\alpha(G)$. We write $h(G)$ for the minimum size of such a set.
All graphs here are finite and simple. We use $n$ for the number of vertices.
-/

namespace Lax490680.Transversal
/-- The order of the quantifiers allows the independent set to depend on the set to avoid. -/
def HitsMax {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∀ I : Finset V, G.IsIndepSet (↑I : Set V) → I.card = G.indepNum → ¬ Disjoint I P

end Lax490680.Transversal
