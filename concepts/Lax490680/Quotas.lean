import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
---
title: Two consecutive targets on the same set of units
type: lemma
---
Let $T>2h$. To attain either $k$ or $k+1$, give each of $T$ units the
value $\lfloor k/(T-2h)\rfloor$ or one more. Which units receive the
larger value can depend on the target. Both classes contain at least $h$
units. Omitting any $h$ from each class leaves precisely the desired sum.
-/

namespace Lax490680.Quotas
open Finset
open scoped Classical

axiom split (C : Type) [Fintype C] (h k : ℕ) (room : 2*h < Fintype.card C) :
    ∃ G : Bool → Finset C, (∀ j, h ≤ (G j).card ∧ (G j).card+h ≤ Fintype.card C) ∧
      ∀ j : Bool, ∀ A : Finset C,
        (G j ∩ A).card = (G j).card - h →
        (A \ G j).card = Fintype.card C - (G j).card - h →
        (∑ c ∈ A, (k / (Fintype.card C - 2*h) + (decide (c ∈ G j)).toNat)) = k + j.toNat

end Lax490680.Quotas
