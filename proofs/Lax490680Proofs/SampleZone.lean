import Lax490680Proofs.SampleLow
import Lax490680Proofs.SampleExposed

namespace Lax490680Proofs

/-! Conditional rarity is inherited under restriction to disjoint
supports. We group physical locations, first by the output slot in
which they occur, and then by the unit inside that slot. -/

open Finset ShortClauses MaximumTransversals.Prob
open scoped Classical
noncomputable section
namespace Slots

variable {A C D X I : Type} [Fintype A]

def zone (f : A → I) (B : A → Finset X) (i : I) : Finset X :=
  (univ.filter fun a => f a = i).biUnion B

theorem zone_subset (f : A → I) (B : A → Finset X) {U : Finset X}
    (h : ∀ a, B a ⊆ U) (i : I) : zone f B i ⊆ U := by
  intro x hx
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
  exact h a ha

theorem zone_contains (f : A → I) (B : A → Finset X) {a : A} {i : I}
    (h : f a = i) : B a ⊆ zone f B i :=
  subset_biUnion_of_mem B (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem zone_apart (f : A → I) (B : A → Finset X)
    (sep : ∀ a b, b ≠ a → Disjoint (B b) (B a)) :
    ∀ i j, j ≠ i → Disjoint (zone f B j) (zone f B i) := by
  intro i j ne
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨a,ha,ma⟩ := mem_biUnion.mp hx
  obtain ⟨b,hb,mb⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (sep b a (fun e => ne
    (((mem_filter.mp ha).2.symm.trans (congrArg f e)).trans (mem_filter.mp hb).2))) ma mb

variable {p t q : ℝ} {bad : Finset A → Prop} [Fintype C]

def growUnit (V : C → Prop) : Growth V D A → C
  | .inl ((u,_),_) => u.1
  | .inr (u,_,_,_) => u.1

theorem rising (V : C → Prop) (D : Type) [Fintype D] (M : ℕ)
    (h : Reliable bad t p) (hp : 0 ≤ p)
    (bound : (Fintype.card C * (Fintype.card (D × Label) * p))^M ≤ q) :
    Reliable (faulty V D M bad) t q := by
  intro Ω X _ Z U B E each sub sep
  let R := zone (growUnit V) B
  let event := fun c (d : D × Label) x => bad (subLoss V (E x) c d.1 d.2)
  have pieces (c : C) (d : D × Label) : Rare Z (R c) (event c d) p := by
    apply h Z _ (fun a => B (project V c d.1 d.2 a))
      (fun x => subLoss V (E x) c d.1 d.2)
      (fun a => (each _).equiv (fun _ => mem_subLoss.symm))
    · intro a
      apply zone_contains
      unfold project
      split <;> rfl
    · intro a b ne
      apply sep
      intro eq
      apply ne
      by_cases yes : V c <;> simpa [project,yes] using eq
  apply ((damaged_rate M R event hp pieces
    (zone_subset _ B sub) (zone_apart _ B sep)).relax bound).equiv
  intro x
  simp [faulty,Nested.damaged,event]
  apply iff_of_eq
  apply congrArg (fun s : Finset C => M < s.card)
  ext c
  simp

/-- Conditional bound for the slot test after exposure into permanent
and individual positions. The two rates of loss may differ. -/
def Stable {P X : Type} (bad : Finset (P ⊕ X) → Prop) (p t q : ℝ) : Prop :=
  ∀ {Ω U : Type} [Fintype Ω] (Z : Ω → Finset U) (R : Finset U)
    (B : P ⊕ X → Finset U) (E : Ω → Finset (P ⊕ X)),
    (∀ a, Rare Z (B a) (fun x => a ∈ E x) (Sum.elim (fun _ => p) (fun _ => t) a)) →
    (∀ a, B a ⊆ R) →
    (∀ a b, b ≠ a → Disjoint (B b) (B a)) →
    Rare Z R (fun x => bad (E x)) q

def exUnit (V : C → Prop) :
    ({u // ¬V u} × D) ⊕ ({u//V u} × D × A × Label) → C
  | .inl (u,_) => u.1
  | .inr (u,_,_,_) => u.1

theorem exposure (V : C → Prop) (D : Type) [Fintype D] (M : ℕ)
    (h : Reliable bad t p) (hp : 0 ≤ p)
    (bound : (Fintype.card C * (Fintype.card (D × Label) * p))^M ≤ q) :
    Stable (exposed V D M bad) p t q := by
  intro Ω X _ Z U B E each sub sep
  let R := zone (exUnit V) B
  let event := fun c (d : D × Label) x => if yes : V c then
      bad (exLoss V (E x) ⟨c,yes⟩ d.1 d.2) else Sum.inl (⟨c,yes⟩,d.1) ∈ E x
  have pieces (c : C) (d : D × Label) : Rare Z (R c) (event c d) p := by
    by_cases yes : V c
    · simp only [event,yes,dite_true]
      apply h Z _ (fun a => B (.inr (⟨c,yes⟩,d.1,a,d.2)))
        (fun x => exLoss V (E x) ⟨c,yes⟩ d.1 d.2)
        (fun a => (each _).equiv (fun _ => mem_exLoss.symm))
      · exact fun a => zone_contains _ _ rfl
      · intro a b ne
        apply sep
        simpa
    · simp only [event,yes,dite_false]
      exact (each (.inl (⟨c,yes⟩,d.1))).extend (zone_contains _ _ rfl)
  apply ((damaged_rate M R event hp pieces
    (zone_subset _ B sub) (zone_apart _ B sep)).relax bound).equiv
  intro x
  have eq (c : C) : (∃ d, event c d x) ↔ ∃ d : D,
      if yes : V c then ∃ l, bad (exLoss V (E x) ⟨c,yes⟩ d l)
      else Sum.inl (⟨c,yes⟩,d) ∈ E x := by
    by_cases yes : V c <;> simp [event,yes]
  simp only [Nested.damaged,exposed,eq]
  apply iff_of_eq
  apply congrArg (fun s : Finset C => M < s.card)
  ext c
  simp

end Slots
end
