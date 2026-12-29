import Lax490680.Transversal

/-!
---
title: A uniform bound in terms of the distance from half density
type: theorem
---
There are absolute integers $A,F$ such that whenever
$1\le k\le cN$ and $0<c\le 1/2-2^{-j}$, there is a graph on exactly
$N$ vertices with independence number exactly $k$ and
$h(G)\ge 2^{-(A+j)^F}N$. Both constants precede the choice of $j$.
-/

namespace Lax490680.Dyadic
open Lax490680.Transversal

axiom dyadic :
    ∃ A F : ℕ, ∀ j : ℕ, ∀ c : ℝ, 0 < c → c + (1/2)^j ≤ 1/2 →
      ∀ N k : ℕ, 1 ≤ k → (k : ℝ) ≤ c*N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ G.indepNum = k ∧
        ∀ P, HitsMax G P → N ≤ 2^((A+j)^F) * P.card

end Lax490680.Dyadic
