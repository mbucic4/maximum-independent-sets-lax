import Lax490680Proofs.SampleZone
import Lax490680Proofs.SamplePresent
import Lax490680Proofs.VolOpen
import Lax490680Proofs.VolBundle

namespace Lax490680Proofs

/-! Promotion and slot substitution preserve the mixed conditional
erasure bounds. Products are never assumed independent here. -/

open Finset ShortClauses MaximumTransversals.Prob
open scoped Classical
noncomputable section
namespace Slots

variable {P X Y A C D Q T I Ω U : Type}
  {p t q r : ℝ} [Fintype Ω] {Z : Ω → Finset U}

def Mixed (Z : Ω → Finset U) (E : Ω → Finset (P ⊕ X)) (p t : ℝ) : Prop :=
  ∃ B : P ⊕ X → Finset U,
    (∀ a, Rare Z (B a) (fun x => a ∈ E x) (Sum.elim (fun _ => p) (fun _ => t) a)) ∧
    ∀ a b, b ≠ a → Disjoint (B b) (B a)

theorem sample_mixed [Fintype (P ⊕ X)] [DecidableEq (P ⊕ X)] [DecidableEq Y]
    (ty : X → Y) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    let E := sample (tag (P := P) ty) (rates p t)
    Mixed E E p t := by
  intro E
  refine ⟨fun a => {a},?_,fun a b ne => disjoint_singleton.mpr ne⟩
  intro a
  have law := atom (tag (P := P) ty) (rates p t)
    (fun j => by cases j <;> first | exact hp | exact ht) a
  cases a <;> exact law

def aboveIndex : (Q × P) ⊕ ((Q × X) ⊕ T) → Q ⊕ T
  | .inl (i,_) => .inl i
  | .inr (.inl (i,_)) => .inl i
  | .inr (.inr x) => .inr x

section Above
variable [Fintype Q] [Fintype P] [Fintype X] [Fintype T]
    {E : Ω → Finset ((Q × P) ⊕ ((Q × X) ⊕ T))} {bad : Finset (P ⊕ X) → Prop}

theorem Mixed.above (m : Mixed Z E p t) (h : Stable bad p t q) :
    Mixed Z (fun x => Frame.above (E x) bad) q t := by
  obtain ⟨B,each,sep⟩ := m
  refine ⟨zone aboveIndex B,?_,zone_apart _ B sep⟩
  rintro (i|u)
  · let f : P ⊕ X → (Q × P) ⊕ ((Q × X) ⊕ T) :=
      Sum.elim (fun p => .inl (i,p)) (fun x => .inr (.inl (i,x)))
    apply Rare.equiv _ (fun x => Frame.above_left.symm)
    apply h Z _ (B ∘ f) (fun x => Frame.inside (E x) i)
    · intro a
      have eq : ∀ x, f a ∈ E x ↔ a ∈ Frame.inside (E x) i :=
        by intro x; simp [f,Frame.inside]
      cases a <;> exact (each _).equiv eq
    · intro a
      apply zone_contains aboveIndex B (a := f a)
      cases a <;> rfl
    · intro a b ne
      apply sep
      intro he
      apply ne
      cases a <;> cases b <;> simp [f] at he ⊢ <;> exact he
  · exact ((each (.inr (.inr u))).extend (zone_contains _ _ rfl)).equiv
      (fun x => Frame.above_right.symm)

end Above

def promoteIndex (V : C → Prop) : Up V D A T → (C × D) ⊕ T
  | .inl (c,d) => .inl (c.1,d)
  | .inr (.inl (c,d,_,_)) => .inl (c.1,d)
  | .inr (.inr z) => .inr z

section Promotion
variable [Fintype C] [Fintype D] [Fintype A] [Fintype T]
    {V : C → Prop} {E : Ω → Finset (Up V D A T)} {bad : Finset A → Prop}

theorem Mixed.promote (m : Mixed Z E p t) (h : Reliable bad t p) (hp : 0 ≤ p) :
    Mixed Z (fun x => promotedLoss V bad (E x)) (4*p) t := by
  obtain ⟨B,each,sep⟩ := m
  let R := zone (promoteIndex V) B
  refine ⟨R,?_,zone_apart _ B sep⟩
  rintro (⟨c,d⟩|u)
  · by_cases yes : V c
    · let i : {c // V c} := ⟨c,yes⟩
      let F := fun l x => bad (labelLoss V (E x) i d l)
      have good (l : Label) : Rare Z (R (.inl (c,d))) (F l) p := by
        apply h Z _ (fun a => B (.inr (.inl (i,d,a,l))))
          (fun x => labelLoss V (E x) i d l)
          (fun a => (each _).equiv (fun _ => mem_labelLoss.symm))
        · exact fun a => zone_contains _ _ rfl
        · intro a b ne
          apply sep
          simpa
      have all := Rare.join univ F (fun l _ => good l)
      rw [card_univ,show Fintype.card Label = 4 by decide,Nat.cast_ofNat] at all
      apply all.equiv
      intro x
      apply Iff.trans _ (mem_promoted_sender i d).symm
      simp only [mem_univ,true_and]
      rfl
    · let i : {c // ¬V c} := ⟨c,yes⟩
      have raw := each (.inl (i,d))
      have le : p ≤ 4*p := by linarith
      exact ((raw.relax le).extend (zone_contains _ _ rfl)).equiv
        (fun _ => (mem_promoted_plain i d).symm)
  · exact ((each (.inr (.inr u))).extend (zone_contains _ _ rfl)).equiv
      (fun x => mem_promoted_wing.symm)

end Promotion

end Slots
end
