import Lax490680Proofs.ClauseCover
import Lax490680Proofs.Frequencies
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses
open scoped Classical
noncomputable section

variable {C D A : Type}

abbrev Growth (V : C → Prop) (D A : Type) :=
  (({c // ¬V c} × D) × A) ⊕ ({c // V c} × D × A × Label)

def project (V : C → Prop) (c : C) (d : D) (l : Label) (a : A) : Growth V D A :=
  if h : V c then .inr (⟨c,h⟩,d,a,l) else .inl ((⟨c,h⟩,d),a)

def subLoss [Fintype A] (V : C → Prop) (E : Finset (Growth V D A))
    (c : C) (d : D) (l : Label) : Finset A :=
  univ.filter fun a => project V c d l a ∈ E

@[simp] theorem mem_subLoss [Fintype A] {V : C → Prop} {E : Finset (Growth V D A)}
    {c : C} {d : D} {l : Label} {a : A} :
    a ∈ subLoss V E c d l ↔ project V c d l a ∈ E :=
  mem_filter.trans (and_iff_right (mem_univ _))

def faulty [Fintype C] [Fintype A] (V : C → Prop) (D : Type) (L : ℕ)
    (bad : Finset A → Prop) (E : Finset (Growth V D A)) : Prop :=
  L < (univ.filter fun c => ∃ d : D, ∃ l : Label, bad (subLoss V E c d l)).card

end
end Slots
