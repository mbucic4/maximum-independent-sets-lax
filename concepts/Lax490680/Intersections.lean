import Mathlib.Data.Finset.Card

/-!
---
title: A family of sets with small pairwise intersections
type: lemma
---
For $\ell=rK$ we can choose $2^r$ sets of size $\ell$ on an
$\ell$ by $16K$ grid, with fewer than $r$ common elements in any pair.
The construction uses the graphs of words.
-/

namespace Lax490680.Intersections
variable {l r K m : ℕ}

axiom sets (hk : 0 < K) (hr : 0 < r) (hl : l = r*K) (many : m ≤ 2^r) :
    ∃ T : Fin m → Finset (Fin l × Fin (16*K)), (∀ i, (T i).card = l) ∧
      ∀ i j, i ≠ j → (T i ∩ T j).card * K < l

end Lax490680.Intersections
