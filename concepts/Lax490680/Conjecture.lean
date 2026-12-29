import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic

/-!
---
title: A counterexample to the Bollobás–Erdős–Tuza conjecture
type: theorem
---
In the original clique formulation, the conjecture asks for a set of
$o(N)$ vertices meeting every maximum clique whenever the clique number
is at least $cN$ for a fixed $c>0$. For every $0<c<1/2$ this assertion
is false. The statement spells out both the little-oh quantifiers and
the meaning of meeting every maximum clique.
-/

namespace Lax490680.Conjecture
axiom counterexample {c : ℝ} (pos : 0 < c) (small : c < 1 / 2) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = N →
          c*N ≤ G.cliqueNum →
          ∃ P : Finset V, (P.card : ℝ) ≤ ε*N ∧
            ∀ K : Finset V, G.IsClique (↑K : Set V) → K.card = G.cliqueNum → ¬ Disjoint K P)

end Lax490680.Conjecture
