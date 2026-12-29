import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

/-!
---
title: Sharing positions between many schedules
type: lemma
---
There are $2^\mu$ schedules on $2^\tau$ positions, one plan per colour.
In each schedule the move sends a position to the zero fibre of its word
map. Keeping the original word makes this a bijection onto the zero fibre
times the set of words. A foreign move can land in our zero fibre only
from a position with a binary word in our schedule. These exceptional
positions are disjoint across colours within a schedule.
-/

namespace Lax490680.Placement
abbrev Word (r : ℕ) := Fin r → ZMod 4
def binary {r : ℕ} (w : Word r) : Prop := ∀ i, w i = 0 ∨ w i = 1

structure Plan (S X : Type) (r : ℕ) where
  bin : S → X → Word r
  move : S → X → X
  zero : ∀ s x, bin s (move s x) = 0
  inj : ∀ s, Function.Injective (fun x => (move s x, bin s x))
  onto : ∀ s y w, bin s y = 0 → ∃ x, move s x = y ∧ bin s x = w
  meet : ∀ s t, s ≠ t → ∀ x, bin s (move t x) = 0 → binary (bin s x)

structure Family (S X Y : Type) (r : ℕ) where
  plan : Y → Plan S X r
  exclusive : ∀ s x i j, binary ((plan i).bin s x) → binary ((plan j).bin s x) → i = j

axiom family {r τ v μ : ℕ} {Y : Type} [Fintype Y]
    (colours : Fintype.card Y ≤ 2^r) (pos : 0 < μ) (cap : μ ≤ 2^v)
    (room : 512*(v+4)*μ*r ≤ τ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Family (Fin (2^μ)) X Y r), Fintype.card X = 2^τ

end Lax490680.Placement
