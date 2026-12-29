import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
---
title: Filling the remaining slots with copies of a graph
type: lemma
---
A slot is a place for a copy of $H$, with a specified set of neighbours
in the exterior graph $G$ for each position. Assume that the total weight
of an independent exterior set and all unblocked positions is at most $t$
whenever each position has integer weight at most four and each slot has
weight at most $s$. Also assume $H$ attains its maximum $s$ after any $L$
deletions.

One graph of independence number at most $t$ works for all choices of
independent exterior set $I$ and slots $U$ with $|I|+s|U|=t$. If $I$
blocks at most $L$ positions in each chosen slot, we can attain $t$
using these slots and exterior vertices alone.
-/

namespace Lax490680.Filling
open Finset

axiom fill {A P X : Type} [Fintype A] [Fintype P] [Fintype X] {s L t : ℕ}
    (H : SimpleGraph A) (G : SimpleGraph X) (touch : X → P → A → Prop)
    (bound : H.indepNum ≤ s)
    (avoid : ∀ M : Finset A, M.card ≤ L → ∃ J : Finset A,
      H.IsIndepSet J ∧ J.card = s ∧ Disjoint J M)
    (capacity : ∀ I : Finset X, G.IsIndepSet I → ∀ w : P → A → ℕ,
      (∀ p a, w p a ≤ 4) → (∀ p, ∑ a, w p a ≤ s) →
      (∀ x ∈ I, ∀ p a, touch x p a → w p a = 0) →
      I.card + ∑ p, ∑ a, w p a ≤ t) :
    ∃ K : SimpleGraph ((P × A) ⊕ X), K.indepNum ≤ t ∧
      ∀ (I : Finset X) (U : Finset P), G.IsIndepSet I → I.card + U.card * s = t →
        (∀ p ∈ U, ∃ M : Finset A, M.card ≤ L ∧ ∀ x ∈ I, ∀ a, touch x p a → a ∈ M) →
        ∃ J : Finset ((P × A) ⊕ X), K.IsIndepSet J ∧ J.card = t ∧
          ∀ v ∈ J, Sum.elim (fun pa => pa.1 ∈ U) (fun x => x ∈ I) v

end Lax490680.Filling
