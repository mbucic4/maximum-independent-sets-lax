import Lax490680.Target

/-!
---
title: Adjusting the order by taking a complete join
type: lemma
---
A graph with the prescribed independence number $k>0$ and order at most
$k/c$ gives a graph on any specified $N\ge k/c$ vertices. It keeps
independence number $k$ and loses at most a factor two in the lower
bound on the transversal ratio.
-/

namespace Lax490680.Padding
open Lax490680.Transversal Lax490680.Target

axiom pad {c β : ℝ} {k N : ℕ} (a : Unpadded c β k) (hc : 0 < c) (hb : 0 ≤ β)
    (hk : 1 ≤ k) (room : (k : ℝ) ≤ c*N) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = N ∧ G.indepNum = k ∧ ∀ P, HitsMax G P → β/2*N ≤ P.card

end Lax490680.Padding
