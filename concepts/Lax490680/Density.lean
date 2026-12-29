import Lax490680.Transversal

/-!
---
title: Counterexamples at every fixed density below one half
type: theorem
---
For each $0<c<1/2$ there is a constant $b>0$ such that for **every**
sufficiently large $N$ some graph on $N$ vertices satisfies
$cN<\alpha(G)\le cN+1$ and $h(G)\ge bN$.
-/

namespace Lax490680.Density
open Lax490680.Transversal

axiom at_density {c : ℝ} (pos : 0 < c) (small : c < 1 / 2) :
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ c*N < G.indepNum ∧ (G.indepNum : ℝ) ≤ c*N+1 ∧
        ∀ P, HitsMax G P → b*N ≤ P.card

end Lax490680.Density
