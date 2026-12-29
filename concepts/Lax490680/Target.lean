import Lax490680.Transversal

/-!
---
title: Prescribing the independence number
type: definition
---
Before adjusting the number of vertices we require a graph with
$\alpha(G)=k$, at most $k/c$ vertices, and $h(G)\ge\beta|V(G)|$.
The order of this graph may depend on $k$.
-/

namespace Lax490680.Target
open Lax490680.Transversal

def Unpadded (c β : ℝ) (k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    c * Fintype.card V ≤ k ∧ G.indepNum = k ∧
      ∀ P, HitsMax G P → β * Fintype.card V ≤ (P.card : ℝ)

end Lax490680.Target
