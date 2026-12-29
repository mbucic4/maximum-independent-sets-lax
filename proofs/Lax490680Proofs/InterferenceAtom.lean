/-
The enlarged atom in Supplement A. Its extra clique can be forgone
at exact cost one. Both options tolerate all h deletions. The starting
graphs include the quadratic-array graphs from Seed.
-/
import Lax490680Proofs.Base

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.Interference.Adjustment

variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]

/-- At the full value the distinguished clique has to be touched.
There is an alternative of value one less avoiding that clique. -/
structure Options (Γ : SimpleGraph X) (C : Finset X) (h s : ℕ) : Prop where
  cap : ∀ A : Finset X, Γ.IsIndepSet A → A.card ≤ s
  off : ∀ A : Finset X, Γ.IsIndepSet A → Disjoint A C → A.card < s
  full : ∀ D : Finset X, D.card ≤ h → Realizes Γ s D
  reduced : ∀ D : Finset X, D.card ≤ h →
    ∃ A : Finset X, Γ.IsIndepSet A ∧ A.card + 1 = s ∧ Disjoint A D ∧ Disjoint A C

omit [DecidableEq X] in
theorem Options.value {Γ : SimpleGraph X} {C : Finset X} {h s : ℕ}
    (o : Options Γ C h s) : Γ.indepNum = s := by
  obtain ⟨A,hA⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := Γ)
  obtain ⟨B,hB,size,_⟩ := o.full ∅ (by simp)
  exact le_antisymm (hA.card_eq.symm.le.trans (o.cap _ hA.isIndepSet))
    (size.symm.le.trans hB.card_le_indepNum)

variable (H : SimpleGraph V) (f : V ↪ X)

def extra : Finset X := univ \ univ.map f

/-- A disjoint clique on exactly the sites outside the given graph. -/
def enlarged : SimpleGraph X where
  Adj x y := (x ∈ extra f ∧ y ∈ extra f ∧ x ≠ y) ∨
    ∃ u v, f u = x ∧ f v = y ∧ H.Adj u v
  symm := by
    constructor
    rintro x y (⟨a,b,c⟩|⟨u,v,rfl,rfl,e⟩)
    · exact Or.inl ⟨b,a,c.symm⟩
    · exact Or.inr ⟨v,u,rfl,rfl,e.symm⟩
  loopless := by
    constructor
    rintro x (⟨_,_,ne⟩|⟨u,v,rfl,eq,e⟩)
    · exact ne rfl
    · exact e.ne (f.injective eq.symm)

lemma outside (u : V) : f u ∉ extra f :=
  fun h => (mem_sdiff.mp h).2 (mem_map.mpr ⟨u,mem_univ _,rfl⟩)

lemma cap_outside (A : Finset X) (ok : (enlarged H f).IsIndepSet A) :
    (A \ extra f).card ≤ H.indepNum := by
  let B := univ.filter (fun v => f v ∈ A)
  have ind : H.IsIndepSet B := by
    intro x hx y hy ne e
    exact ok (mem_filter.mp hx).2 (mem_filter.mp hy).2 (f.injective.ne ne)
      (Or.inr ⟨x,y,rfl,rfl,e⟩)
  have sub : A \ extra f ⊆ B.map f := by
    intro x hx
    obtain ⟨inside,plain⟩ := mem_sdiff.mp hx
    have mem : x ∈ univ.map f := by
      by_contra off
      exact plain (mem_sdiff.mpr ⟨mem_univ _,off⟩)
    obtain ⟨u,hu,rfl⟩ := mem_map.mp mem
    exact mem_map.mpr ⟨u,mem_filter.mpr ⟨hu,inside⟩,rfl⟩
  simpa only [card_map] using (card_le_card sub).trans
    ((card_map f).le.trans ind.card_le_indepNum)

lemma cap_inside (A : Finset X) (ok : (enlarged H f).IsIndepSet A) :
    (A ∩ extra f).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  exact ok (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
    (Or.inl ⟨(mem_inter.mp hx).2,(mem_inter.mp hy).2,ne⟩)

variable {h : ℕ}

theorem enlarge (survive : ∀ D : Finset V, D.card ≤ h → Realizes H H.indepNum D)
    (room : Fintype.card V + h < Fintype.card X) :
    Options (enlarged H f) (extra f) h (H.indepNum+1) := by
  have reduced (D : Finset X) (few : D.card ≤ h) :
      ∃ A : Finset X, (enlarged H f).IsIndepSet A ∧ A.card = H.indepNum ∧
        Disjoint A D ∧ Disjoint A (extra f) := by
    let B := univ.filter (fun v => f v ∈ D)
    have small : B.card ≤ h := by
      have sub : B.map f ⊆ D := by
        intro x hx
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hu).2
      simpa using (card_le_card sub).trans few
    obtain ⟨A,ok,count,dis⟩ := survive B small
    refine ⟨A.map f,?_,by rw [card_map,count],?_,?_⟩
    · intro x hx y hy ne e
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      rcases e with hit | ⟨u',v',a,b,edge⟩
      · exact outside f u hit.1
      · obtain rfl := f.injective a
        obtain rfl := f.injective b
        exact ok hu hv edge.ne edge
    · apply disjoint_left.mpr
      intro x hx hd
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      exact disjoint_left.mp dis hu (mem_filter.mpr ⟨mem_univ _,hd⟩)
    · apply disjoint_left.mpr
      intro x hx inside
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact outside f u inside
  refine ⟨?_,?_,?_,?_⟩
  · intro A ok
    have := cap_outside H f A ok
    have := cap_inside H f A ok
    have := card_sdiff_add_card_inter A (extra f)
    omega
  · intro A ok dis
    have le := cap_outside H f A ok
    rw [sdiff_eq_self_of_disjoint dis] at le
    exact Nat.lt_succ_of_le le
  · intro D few
    obtain ⟨A,ok,size,dis,side⟩ := reduced D few
    have plenty : D.card < (extra f).card := by
      rw [extra,card_sdiff_of_subset (subset_univ _),card_map,card_univ,card_univ]
      omega
    obtain ⟨x,hx,free⟩ := not_subset.mp (fun h => plenty.not_ge (card_le_card h))
    have ne : x ∉ A := fun ha => disjoint_left.mp side ha hx
    have safe (y : X) (hy : y ∈ A) : ¬(enlarged H f).Adj x y := by
      rintro (hit|⟨v,_,rfl,_,_⟩)
      · exact disjoint_left.mp side hy hit.2.1
      · exact outside f v hx
    refine ⟨insert x A,?_,by rw [card_insert_of_notMem ne,size],?_⟩
    · intro u hu v hv diff e
      obtain (rfl|hu') := mem_insert.mp hu <;> obtain (rfl|hv') := mem_insert.mp hv
      · exact diff rfl
      · exact safe v hv' e
      · exact safe u hu' e.symm
      · exact ok hu' hv' diff e
    · exact disjoint_insert_left.mpr ⟨free,dis⟩
  · intro D few
    obtain ⟨A,ok,size,dis,side⟩ := reduced D few
    exact ⟨A,ok,by rw [size],dis,side⟩

theorem enlarge_fin {q : ℕ}
    (survive : ∀ D : Finset V, D.card ≤ h → Realizes H H.indepNum D)
    (size : q = Fintype.card V + h + 1) :
    ∃ (Γ : SimpleGraph (Fin q)) (C : Finset (Fin q)),
      Options Γ C h (H.indepNum+1) ∧ C.card = h+1 := by
  have room : Fintype.card V + h < Fintype.card (Fin q) := by rw [Fintype.card_fin]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin q) by omega)
  refine ⟨_,_,enlarge H e survive room,?_⟩
  rw [extra,card_sdiff_of_subset (subset_univ _),card_map,card_univ,card_univ,Fintype.card_fin]
  omega

end MaximumTransversals.Interference.Adjustment
