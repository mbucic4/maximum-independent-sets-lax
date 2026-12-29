import Lax490680.Target

/-!
---
title: The recursive construction
type: proposition
---
There are absolute integers $A,F$ with the following property.
Fix $0<c\le 1/2-2^{-j}$. One constant $\beta\ge 2\cdot 2^{-(A+j)^F}$
works for every positive integer $k$. We can attain $\alpha(G)=k$ on at
most $k/c$ vertices with $h(G)\ge\beta |V(G)|$.
-/

namespace Lax490680.Construction
open Lax490680.Target

axiom construct :
    ∃ A F : ℕ, ∀ j : ℕ, ∀ c : ℝ, 0 < c → c + (1/2)^j ≤ 1/2 →
      ∃ β : ℝ, 0 < β ∧ ((1:ℝ)/2)^((A+j)^F) ≤ β/2 ∧
        ∀ k : ℕ, 1 ≤ k → Unpadded c β k

end Lax490680.Construction
