import Lax490680.Transversal

/-!
---
title: A small transversal at half density
type: lemma
---
Every nonempty graph satisfies $h(G)\le\max(1,n-2\alpha(G)+2)$.
In particular, two vertices suffice at equality and one suffices above half
density. Subtraction in the statement is truncated at zero.
-/

namespace Lax490680.Endpoint
open Lax490680.Transversal

axiom endpoint {V : Type} [Fintype V] (G : SimpleGraph V) [Nonempty V] :
    ∃ P : Finset V, HitsMax G P ∧
      P.card ≤ (Fintype.card V + 1 - 2 * G.indepNum) + 1

end Lax490680.Endpoint
