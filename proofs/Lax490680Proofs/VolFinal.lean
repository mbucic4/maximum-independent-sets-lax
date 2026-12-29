/-
Realize the remaining slots by ordinary graphs. This also supplies
the upper bound when a growing frame is itself made concrete.
-/
import Lax490680Proofs.VolGather

import Lax490680.Filling

namespace Lax490680Proofs

namespace Slots.Frame
open Finset Gather
open scoped Classical
noncomputable section

variable {A Y P X : Type} [Fintype A] [Fintype P]
  {col : A → Y} {ty : X → Y} {s L t : ℕ}
  {bad : Finset A → Prop} (F : Frame A Y P X col ty s L t)
  (B : Stock A Y col s L bad)

def filled {A P X : Type} (H : SimpleGraph A) (G : SimpleGraph X)
    (touch : X → P → A → Prop) : SimpleGraph ((P×A)⊕X) where
  Adj
    | .inl (p,a), .inl (q,b) => p = q ∧ H.Adj a b
    | .inl (p,a), .inr x => touch x p a
    | .inr x, .inl (p,a) => touch x p a
    | .inr x, .inr y => G.Adj x y
  symm := by
    constructor
    rintro (⟨p,a⟩|x) (⟨q,b⟩|y) h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    constructor
    rintro (⟨p,a⟩|x) h
    · exact h.2.ne rfl
    · exact h.ne rfl

/--
---
conclusion: Lax490680.Filling.fill
---
Put a copy of the block graph in each slot. The indicator functions of
the chosen vertices satisfy the weight constraints. Conversely each
chosen copy can avoid the positions blocked by the exterior set.
-/
theorem fill_slots {A P X : Type} [Fintype A] [Fintype P] [Fintype X] {s L t : ℕ}
    (H : SimpleGraph A) (G : SimpleGraph X) (touch : X → P → A → Prop)
    (bound : H.indepNum ≤ s)
    (avoid : ∀ M : Finset A, M.card ≤ L → ∃ J : Finset A,
      H.IsIndepSet J ∧ J.card = s ∧ Disjoint J M)
    (capacity : ∀ I : Finset X, G.IsIndepSet I → ∀ w : P → A → ℕ,
      (∀ p a, w p a ≤ 4) → (∀ p, ∑ a, w p a ≤ s) →
      (∀ x ∈ I, ∀ p a, touch x p a → w p a = 0) →
      I.card + ∑ p, ∑ a, w p a ≤ t) :
    ∃ K : SimpleGraph ((P × A) ⊕ X), K.indepNum ≤ t ∧
      ∀ (I : Finset X) (U : Finset P), G.IsIndepSet I → I.card + U.card * s = t →
        (∀ p ∈ U, ∃ M : Finset A, M.card ≤ L ∧ ∀ x ∈ I, ∀ a, touch x p a → a ∈ M) →
        ∃ J : Finset ((P × A) ⊕ X), K.IsIndepSet J ∧ J.card = t ∧
          ∀ v ∈ J, Sum.elim (fun pa => pa.1 ∈ U) (fun x => x ∈ I) v := by
  refine ⟨filled H G touch,?_,?_⟩
  · obtain ⟨J,hJ⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := filled H G touch)
    rw [← hJ.card_eq]
    have ok := safe_of_ind hJ.isIndepSet
    obtain ⟨I,U,rfl⟩ := Gather.split J
    have safe : Safe G I := fun x hx y hy => ok (.inr x) (mem_right.mpr hx)
      (.inr y) (mem_right.mpr hy)
    have inside (p : P) : Safe H (U p) := fun a ha b hb e =>
      ok (.inl (p,a)) (mem_left.mpr ha) (.inl (p,b)) (mem_left.mpr hb) ⟨rfl,e⟩
    let w (p : P) (a : A) := if a ∈ U p then 1 else 0
    have sum (p : P) : ∑ a, w p a = (U p).card := by simp [w]
    have cap (p : P) : ∑ a, w p a ≤ s := by
      rw [sum]
      exact (inside p).ind.card_le_indepNum.trans bound
    have block (x) (hx : x ∈ I) (p a) (edge : touch x p a) : w p a = 0 :=
      if_neg fun ha => ok (.inr x) (mem_right.mpr hx) (.inl (p,a)) (mem_left.mpr ha) edge
    rw [count]
    simpa only [sum] using capacity I safe.ind w (by intro p a; unfold w; split <;> decide) cap block
  intro I U safe size_total width
  have aux (p : P) : ∃ J : Finset A, Safe H J ∧
      J.card = (if p ∈ U then s else 0) ∧ (∀ a ∈ J, p ∈ U) ∧
      (∀ a ∈ J, ∀ x ∈ I, ¬touch x p a) := by
    by_cases hp : p ∈ U
    · obtain ⟨M,small,hit⟩ := width p hp
      obtain ⟨J,ok,size,avoid⟩ := avoid M small
      exact ⟨J,safe_of_ind ok,by rw [if_pos hp]; exact size,fun _ _ => hp,
        fun a ha x hx he => disjoint_left.mp avoid ha (hit x hx a he)⟩
    · exact ⟨∅,by simp [Safe,hp]⟩
  choose D ok size used blocked using aux
  refine ⟨merge I D,Safe.ind ?_,?_,?_⟩
  · rintro (⟨p,a⟩|x) hx (⟨q,d⟩|y) hy e
    · obtain ⟨rfl,adj⟩ := e
      exact ok _ _ (mem_left.mp hx) _ (mem_left.mp hy) adj
    · exact blocked p a (mem_left.mp hx) y (mem_right.mp hy) e
    · exact blocked q d (mem_left.mp hy) x (mem_right.mp hx) e
    · exact (safe_of_ind safe) _ (mem_right.mp hx) _ (mem_right.mp hy) e
  · rw [count]
    simpa [size] using size_total
  · rintro (⟨p,a⟩|x) hx
    · exact used p a (mem_left.mp hx)
    · exact mem_right.mp hx

def materialize : SimpleGraph ((P×A)⊕X) :=
  filled (B.graph false) F.graph F.touch

theorem materialize_proper (x y) (e : (F.materialize B).Adj x y) :
    (Sum.elim (col ∘ Prod.snd) ty) x ≠ (Sum.elim (col ∘ Prod.snd) ty) y := by
  rcases x with ⟨p,a⟩|x <;> rcases y with ⟨q,b⟩|y
  · exact B.proper false _ _ e.2
  · exact (F.colored _ _ _ e).symm
  · exact F.colored _ _ _ e
  · exact F.proper _ _ e

theorem materialize_cap [Fintype X] : (F.materialize B).indepNum ≤ t := by
  obtain ⟨J,hJ⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := F.materialize B)
  rw [← hJ.card_eq]
  have ok := safe_of_ind hJ.isIndepSet
  obtain ⟨I,U,rfl⟩ := Gather.split J
  have safe : Safe F.graph I := fun x hx y hy => ok (.inr x) (mem_right.mpr hx)
    (.inr y) (mem_right.mpr hy)
  have inside (p : P) : Safe (B.graph false) (U p) := fun a ha b hb e =>
    ok (.inl (p,a)) (mem_left.mpr ha) (.inl (p,b)) (mem_left.mpr hb) ⟨rfl,e⟩
  let w (p : P) (a : A) := if a ∈ U p then 1 else 0
  have sum (p : P) : ∑ a, w p a = (U p).card := by simp [w]
  have cap (p : P) : ∑ a, w p a ≤ s := by
    rw [sum]
    exact (inside p).ind.card_le_indepNum.trans (B.cap false)
  have block (x) (hx : x ∈ I) (p a) (edge : F.touch x p a) : w p a = 0 :=
    if_neg fun ha => ok (.inr x) (mem_right.mpr hx) (.inl (p,a)) (mem_left.mpr ha) edge
  rw [count]
  simpa only [sum] using F.upper I safe w (by intro p a; unfold w; split <;> decide) cap block

/-- Strengthened success needed when a frame is opened under existing
contacts. An intact slot avoids the extra losses on every one of its sites. -/
def reserves (E : Finset (P ⊕ X)) (M : ℕ) :=
  ∀ U : Finset ((P×A)⊕X), U.card ≤ 2*M → ∃ I D, F.Ready E I D ∧
    (∀ x ∈ I, Sum.inr x ∉ U) ∧ (∀ p ∈ D, ∀ a, Sum.inl (p,a) ∉ U)

theorem realize [Fintype X] (b : Stock A Y col s L Finset.Nonempty) :
    ∃ G : SimpleGraph ((P×A)⊕X), G.indepNum ≤ t ∧
    ∀ E, F.success E → ∃ J : Finset ((P×A)⊕X),
    G.IsIndepSet J ∧ J.card = t ∧ ∀ x ∈ J, Sum.map Prod.fst id x ∉ E := by
  have avoid (M : Finset A) (small : M.card ≤ L) :
      ∃ J : Finset A, (b.graph false).IsIndepSet J ∧ J.card = s ∧ Disjoint J M := by
    obtain ⟨J,ok,size,free⟩ := b.sturdy false ∅ (by simp) M (by omega)
    exact ⟨J,ok,size,disjoint_left.mpr fun a ha => (free a ha).2⟩
  obtain ⟨K,cap,live⟩ := Lax490680.Filling.fill (b.graph false) F.graph F.touch
    (b.cap false) avoid (fun I ok => F.upper I (safe_of_ind ok))
  refine ⟨K,cap,?_⟩
  rintro E ⟨I,U,h⟩
  obtain ⟨J,ind,size,used⟩ := live I U h.safe.ind h.size h.width
  refine ⟨J,ind,size,?_⟩
  rintro (⟨p,a⟩|x) hx
  · exact h.exists_slot p (used _ hx)
  · exact h.clean x (used _ hx)

end
end Slots.Frame
