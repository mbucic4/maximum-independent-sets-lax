/-
Collect disjoint families of vertices. These lemmas use the exact
disjoint-union shape also used by the promotion and opening steps.
-/
import Lax490680Proofs.CapBase

namespace Lax490680Proofs

namespace Slots
open Finset
open scoped Classical
noncomputable section

namespace Gather
variable {P A X : Type} [Fintype P]

def pack (U : P → Finset A) : Finset (P × A) :=
  univ.biUnion fun p => (U p).image (Prod.mk p)

@[simp] theorem pack_mem {U : P → Finset A} {p : P} {a : A} :
    (p,a) ∈ pack U ↔ a ∈ U p := by simp [pack]

theorem pack_count (U : P → Finset A) : (pack U).card = ∑ p, (U p).card := by
  unfold pack
  rw [card_biUnion]
  · exact sum_congr rfl fun p _ => card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
  · intro p _ q _ ne
    apply disjoint_left.mpr
    rintro ⟨i,a⟩ h g
    obtain ⟨_,_,e⟩ := mem_image.mp h
    obtain ⟨_,_,f⟩ := mem_image.mp g
    exact ne (Prod.mk.inj (e.trans f.symm)).1

def merge (I : Finset X) (U : P → Finset A) : Finset ((P × A) ⊕ X) := (pack U).disjSum I

@[simp] theorem mem_left {I : Finset X} {U : P → Finset A} {p : P} {a : A} :
    Sum.inl (p,a) ∈ merge I U ↔ a ∈ U p := by simp [merge]

@[simp] theorem mem_right {I : Finset X} {U : P → Finset A} {x : X} :
    Sum.inr x ∈ merge I U ↔ x ∈ I := by simp [merge]

theorem count (I : Finset X) (U : P → Finset A) :
    (merge I U).card = I.card + ∑ p, (U p).card := by
  rw [merge,card_disjSum,pack_count,add_comm]

variable [Fintype A] [Fintype X]

theorem split (J : Finset ((P × A) ⊕ X)) :
    ∃ (I : Finset X) (U : P → Finset A), J = merge I U := by
  refine ⟨univ.filter (fun x => .inr x ∈ J),fun p => univ.filter (fun a => .inl (p,a) ∈ J),?_⟩
  ext (⟨p,a⟩|x) <;> simp

end Gather

end
end Slots
