import Lax490680Proofs.SharpLists
import Lax490680Proofs.SharpProduct
import Lax490680Proofs.SharpMenu
import Lax490680Proofs.SampleMixed

namespace Lax490680Proofs

/-! A simultaneous choice of shuffles for every unit of every
schedule. The shuffles are fixed once and for all, independently
of the losses that will be tested against them. -/

open Finset MaximumTransversals.Prob MaximumTransversals.Shuffles
open scoped Classical
noncomputable section
namespace Slots.Together

variable {S C K Y P X A W P' X' : Type} {G : Geo S C K Y} {ty : X → Y}
    {V : C → Prop} {s : C → ℕ} {t L price : ℕ}
    [Fintype S] [Fintype C] [Fintype K] [Fintype Y] [Fintype P] [Fintype X]
    [Nonempty C] [DecidableEq S] [DecidableEq C] [DecidableEq K] [DecidableEq Y]
    [DecidableEq P] [DecidableEq X]
    [Fintype (P' ⊕ X')] [DecidableEq (P' ⊕ X')]
    {p₀ t₀ p₁ t₁ q : ℝ} {a b H J J' ℓ m g : ℕ}

local notation "Σ₁" => S → C → group (tag (P := P) ty)

theorem switch (O : Outer G ty W P A V s t L price H)
    (ty' : X' → Y)
    (old : C → Finset (P ⊕ X) → Prop) (new : (Σ₁) → Finset (P' ⊕ X') → Prop)
    (E : Finset (P' ⊕ X') → Finset (Object C K P X))
    (inc : ∀ c D E, D ⊆ E → old c E → old c D)
    (law : ∀ c, Low ty (old c) p₁ t₁ a)
    (mixed : let R := sample (tag (P := P') ty') (rates p₀ t₀); Mixed R (E ∘ R) q t₀)
    (ht : 0 ≤ t₀ ∧ t₀ ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (gap : q + 2/J ≤ p₁) (gap' : t₀ + 2/J + 1/J' ≤ t₁)
    (budget : Drop (Fintype.card C) (Fintype.card S) (Fintype.card (Slot C K Y)) H J ℓ g b)
    (menu : O.menu m) (costs : m+g ≤ a)
    (hj' : 0 < J') (thin : O.thin J') (length : ∀ j, ℓ ≤ (fibre (tag (P := P) ty) j).card)
    (lift : ∀ π D w, O.fit w → (∀ c ∈ O.kept w,
      old c (discard (tag ty) (presented O (E D) w c) (π (O.schedule w) c))) → new π D) :
    ∃ π, Low ty' (new π) p₀ t₀ b := by
  obtain ⟨h, d, e, score, u, v, room, hj, len, units, slack, amplify,
    lists, margin, cost⟩ := budget
  let R := sample (tag (P := P') ty') (rates p₀ t₀)
  let F := fun o x => o ∈ E (R x)
  let p := rates (Y := Y) q t₀
  let spoil := excess (list ty) (p ∘ slotKind) J F h
  have tail : chance spoil ≤ risk (b+1) := by
    obtain ⟨B,each,sep⟩ := mixed
    apply spoil_tail R _ _ _ B hj _ _ sep _ lists margin cost
    · intro j
      change 0 ≤ p (slotKind j) ∧ p (slotKind j) ≤ 1
      cases slotKind j <;> first | exact hq | exact ht
    · intro o
      cases o <;> exact each _
    · intro n
      rw [slot_length]
      exact len.trans (length _)
  let fail := fun c E => ¬old c E
  let problem := fun π x => ¬new π (R x)
  apply pick (q := rates p₁ t₁) (m := m) O.schedule O.kept O.fit
    (fun x w => presented O (E (R x)) w) (fun x => menu (E (R x)))
    fail (fun c D E h hfail success => hfail (inc c D E h success)) law
    problem spoil tail _ _ units ((Nat.add_le_add_left slack m).trans costs) amplify
  · intro x ok
    apply response O (E ∘ R) x p _ hj' hj room thin _ ok
    intro j
    cases j
    · exact (add_zero _).le.trans gap
    · exact gap'
  · intro π x hfail w hw
    by_contra! hcon
    exact hfail (lift π (R x) w hw (fun c hc => not_not.mp (hcon c hc)))

end Slots.Together
end
