import Lax490680.Transversal

/-!
---
title: The exact density threshold
type: theorem
---
For $c>0$, graphs with $\alpha(G)\ge cN$ and $h(G)\ge bN$ for one
constant $b>0$ exist at every sufficiently large order if and only if
$c<1/2$.
-/

namespace Lax490680.Threshold
open Lax490680.Transversal

axiom threshold {c : ℝ} (pos : 0 < c) :
    (∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ c*N ≤ G.indepNum ∧
        ∀ P, HitsMax G P → b*N ≤ P.card) ↔ c < 1 / 2

end Lax490680.Threshold
