import Lax490680Proofs.InducedMatching
import Mathlib.Data.Finset.Card

namespace Lax490680Proofs

/-!
## Paying for unused positions without dedicated bin controllers

Replicate each source at a set of fixed indices Z. A location y
contains all exterior addresses ((y,z),w). Every schedule uses
either the whole location or none of it before omissions. Thus each
unused location can be requested as just one name. At a used location
request only the addresses whose individual sources were omitted.
Each kept exterior position is in two unrequested names.
-/

open Finset
open scoped Classical
noncomputable section
namespace Nested.Induced

abbrev Exterior (X Z : Type) (r : ℕ) := (X × Z) × Word r
abbrev Position (X Z : Type) (r : ℕ) := (X × Z) ⊕ Exterior X Z r
abbrev Name (X Z : Type) (r : ℕ) := X ⊕ Position X Z r

namespace Plan

variable {S X Z : Type} {r : ℕ} (P : Plan S X r)

def positions (s : S) (c : X × Z) : Finset (Position X Z r) :=
  {.inl c, .inr ((P.repeatAt Z).addr s c)}

def names : Position X Z r → Finset (Name X Z r)
  | .inl c => {.inr (.inl c)}
  | .inr a => {.inl a.1.1, .inr (.inr a)}

/-- At every live source of s the entire exterior part of another
schedule misses the range of s, before any s-omissions are made. -/
theorem clear (s t : S) (c : X × Z) (live : P.live s c.1) (ne : s ≠ t) :
    ∀ d : X × Z, (P.repeatAt Z).addr t c ≠ (P.repeatAt Z).addr s d :=
  fun d eq => ne ((P.repeatAt Z).unique s t c d live eq).1.symm

theorem exterior_iff (s : S) (a : Exterior X Z r) :
    (∃ c, (P.repeatAt Z).addr s c = a) ↔ P.bin s a.1.1 = 0 := by
  constructor
  · rintro ⟨c,rfl⟩
    exact P.zero s c.1
  · intro h
    obtain ⟨c,y,b⟩ := (P.repeatAt Z).onto s a.1 a.2 h
    exact ⟨c,Prod.ext y b⟩

variable [Fintype X]

def request (s : S) (D : Finset (X × Z)) : Finset (Name X Z r) :=
  ((univ.filter fun y => P.bin s y ≠ 0).image Sum.inl) ∪
  (D.image fun c => Sum.inr (Sum.inl c)) ∪
  (D.image fun c => Sum.inr (Sum.inr ((P.repeatAt Z).addr s c)))

end Plan
end Nested.Induced
end
