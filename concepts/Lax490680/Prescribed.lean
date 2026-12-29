import Lax490680.Transversal

/-!
---
title: Every prescribed order and independence number
type: theorem
---
For every fixed $0<c<1/2$ there is $b>0$ such that for every pair
of integers $1\le k\le cN$ some graph on $N$ vertices has
$\alpha(G)=k$ and $h(G)\ge bN$. The same constant works for all
orders and all permitted targets.
-/

namespace Lax490680.Prescribed
open Lax490680.Transversal

axiom prescribed :
    ∀ c : ℝ, 0 < c → c < 1/2 → ∃ b : ℝ, 0 < b ∧
      ∀ N k : ℕ, 1 ≤ k → (k : ℝ) ≤ c*N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ G.indepNum = k ∧ ∀ P, HitsMax G P → b*N ≤ P.card

end Lax490680.Prescribed
