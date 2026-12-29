import Lax490680Proofs.SampleFault

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses
open scoped Classical
noncomputable section

variable {C D A : Type} [Fintype A]

def exLoss (V : C → Prop)
    (E : Finset (({u // ¬V u} × D) ⊕ ({u//V u} × D × A × Label)))
    (c : {u // V u}) (d : D) (l : Label) : Finset A :=
  univ.filter fun a => Sum.inr (c,d,a,l) ∈ E

@[simp] theorem mem_exLoss {V : C → Prop}
    {E : Finset (({u // ¬V u} × D) ⊕ ({u//V u} × D × A × Label))}
    {c : {u // V u}} {d : D} {l : Label} {a : A} :
    a ∈ exLoss V E c d l ↔ Sum.inr (c,d,a,l) ∈ E :=
  mem_filter.trans (and_iff_right (mem_univ _))

def exposed [Fintype C] (V:C→Prop) (D:Type) (M:ℕ) (bad:Finset A→Prop)
    (E:Finset (({u // ¬V u} × D) ⊕ ({u//V u} × D × A × Label))) :=
  M < (univ.filter fun c => ∃ d : D,
    if h : V c then ∃ l, bad (exLoss V E ⟨c,h⟩ d l)
    else Sum.inl (⟨c,h⟩,d) ∈ E).card

end
end Slots
