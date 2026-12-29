import Lax490680Proofs.SampleLow
import Lax490680Proofs.CapPlans

namespace Lax490680Proofs

/-!
## Physical and unit erasure patterns
-/
open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots

variable {S C K Y W D A X Z : Type}

abbrev Up (V : C → Prop) (D A Z : Type) :=
  ({c // ¬V c} × D) ⊕ (({c // V c} × D × A × Label) ⊕ Z)

section Check
variable [Fintype A]

def labelLoss (V : C → Prop) (E : Finset (Up V D A Z)) (c : {c // V c})
    (d : D) (l : Label) : Finset A :=
  univ.filter fun a => Sum.inr (Sum.inl (c,d,a,l)) ∈ E

@[simp] theorem mem_labelLoss {V : C → Prop} {E : Finset (Up V D A Z)}
    {c : {c // V c}} {d : D} {l : Label} {a : A} :
    a ∈ labelLoss V E c d l ↔ Sum.inr (Sum.inl (c,d,a,l)) ∈ E :=
  mem_filter.trans (and_iff_right (mem_univ _))

variable [Fintype C] [Fintype D] [Fintype Z]

def promotedLoss (V : C → Prop) (bad : Finset A → Prop) (E : Finset (Up V D A Z)) :
    Finset ((C × D) ⊕ Z) :=
  univ.filter fun j => match j with
    | .inl (c,d) => if h : V c then ∃ l, bad (labelLoss V E ⟨c,h⟩ d l)
                    else Sum.inl (⟨c,h⟩,d) ∈ E
    | .inr z => Sum.inr (Sum.inr z) ∈ E

variable {V : C → Prop} {bad : Finset A → Prop} {E : Finset (Up V D A Z)}

@[simp] theorem mem_promoted_plain (c : {c // ¬V c}) (d : D) :
    Sum.inl (c.val,d) ∈ promotedLoss V bad E ↔ Sum.inl (c,d) ∈ E := by
  simp [promotedLoss,c.property]

@[simp] theorem mem_promoted_sender (c : {c // V c}) (d : D) :
    Sum.inl (c.val,d) ∈ promotedLoss V bad E ↔ ∃ l, bad (labelLoss V E c d l) := by
  simp [promotedLoss,c.property]

@[simp] theorem mem_promoted_wing {z : Z} :
    Sum.inr z ∈ promotedLoss V bad E ↔ Sum.inr (Sum.inr z) ∈ E := by
  simp [promotedLoss]

end Check

section Losses
open MaximumTransversals.Shuffles
variable {G : Geo S C K Y} {V : C → Prop} {s : C → ℕ} {ty : X → Y}
    {t L price h : ℕ} (B : Outer G ty W D A V s t L price h)
    [Fintype D] [Fintype X]

def presented (E : Finset ((C × D) ⊕ (K × X))) (w : W) (c : C) : Finset (D ⊕ X) :=
  univ.filter fun j => match j with
    | .inl d => Sum.inl (c,d) ∈ E
    | .inr x => let z := G.lift (B.schedule w) (ty x) c
                Sum.inr (z,x) ∈ E ∨ ∃ i, B.active w i ∧ B.marks i (.inr (z,x))

variable {B} {E : Finset ((C × D) ⊕ (K × X))} {w : W} {c : C}

@[simp] theorem mem_presented_core {d : D} :
    Sum.inl d ∈ presented B E w c ↔ Sum.inl (c,d) ∈ E := by
  simp [presented]

@[simp] theorem mem_presented_wing {x : X} :
    Sum.inr x ∈ presented B E w c ↔ Sum.inr (G.lift (B.schedule w) (ty x) c,x) ∈ E ∨
      ∃ i, B.active w i ∧ B.marks i (.inr (G.lift (B.schedule w) (ty x) c,x)) := by
  simp [presented]

variable (B)
def Outer.thin [DecidableEq Y] (J : ℕ) : Prop :=
  ∀ w, B.fit w → ∀ c ∈ B.kept w, ∀ y, ((fibre ty y).filter
    fun x => ∃ i, B.active w i ∧ B.marks i (.inr (G.lift (B.schedule w) (ty x) c,x))).card * J ≤
      (fibre ty y).card

end Losses

end Slots
end
