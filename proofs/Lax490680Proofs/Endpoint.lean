/-
Expansion of every nonempty independent set bounds the transversal
number. Taking a maximum independent set as input gives the bound
max(1, n - 2α + 2), including the exact transition at half the order.
-/
import Lax490680Proofs.Avoidance

import Lax490680.Endpoint

namespace Lax490680Proofs
open Finset
namespace MaximumTransversals.Endpoint

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

noncomputable def nb (S : Finset V) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

omit [DecidableEq V] in
lemma mem_nb (S : Finset V) (x : V) :
    x ∈ nb G S ↔ ∃ u ∈ S, G.Adj u x := by
  classical
  simp [nb]

omit [DecidableEq V] in
lemma avoid_nb {S : Finset V} (hs : G.IsIndepSet (S : Set V)) : Disjoint S (nb G S) := by
  apply disjoint_left.mpr
  intro x hx hn
  obtain ⟨y,hy,h⟩ := (mem_nb G S x).mp hn
  exact hs hy hx h.ne h

lemma exchange {S I : Finset V} (hs : G.IsIndepSet (S : Set V))
    (hi : G.IsIndepSet (I : Set V)) (hc : I.card = G.indepNum) :
    S.card ≤ (S ∩ I).card + (nb G S ∩ I).card := by
  let J := I \ nb G S
  have ok : G.IsIndepSet (↑(S ∪ J) : Set V) := by
    intro x hx y hy ne h
    rcases mem_union.mp hx with sx|jx <;> rcases mem_union.mp hy with sy|jy
    · exact hs sx sy ne h
    · exact (mem_sdiff.mp jy).2 ((mem_nb G S _).mpr ⟨x,sx,h⟩)
    · exact (mem_sdiff.mp jx).2 ((mem_nb G S _).mpr ⟨y,sy,h.symm⟩)
    · exact hi (mem_sdiff.mp jx).1 (mem_sdiff.mp jy).1 ne h
  have a : (S ∪ J).card ≤ I.card := hc.symm ▸ ok.card_le_indepNum
  have b : (S ∩ J).card ≤ (S ∩ I).card :=
    card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have c := card_sdiff_add_card_inter I (nb G S)
  rw [inter_comm I] at c
  have d := card_union_add_card_inter S J
  change J.card + _ = _ at c
  omega

lemma inherit {S I : Finset V} (hs : G.IsIndepSet (S : Set V))
    (hi : G.IsIndepSet (I : Set V)) (hc : I.card = G.indepNum)
    {d : ℕ} (h : (nb G S).card < S.card + d) :
    (nb G (S ∩ I)).card < (S ∩ I).card + d := by
  have sub : nb G (S ∩ I) ⊆ nb G S \ I := by
    intro v hv
    obtain ⟨u,hu,uv⟩ := (mem_nb G _ _).mp hv
    obtain ⟨us,ui⟩ := mem_inter.mp hu
    exact mem_sdiff.mpr ⟨(mem_nb G _ _).mpr ⟨u,us,uv⟩,fun vi => hi ui vi uv.ne uv⟩
  have := card_le_card sub
  have a := exchange G hs hi hc
  have b := card_sdiff_add_card_inter (nb G S) I
  omega

/-- If some independent set has fewer than |S| + d neighbours, a
single vertex and at most d other vertices hit all maximum sets. -/
theorem local_bound {J : Finset V} (hne : J.Nonempty)
    (hiJ : G.IsIndepSet (J : Set V)) (d : ℕ)
    (gap : (nb G J).card < J.card + d) :
    ∃ P : Finset V, HitsMax G P ∧ P.card ≤ d+1 := by
  classical
  let nice (S : Finset V) := S.Nonempty ∧ G.IsIndepSet (S : Set V) ∧
      (nb G S).card < S.card + d
  let L := univ.filter nice
  have memL (T : Finset V) : T ∈ L ↔ nice T := by simp [L]
  obtain ⟨S,hS,minS⟩ := exists_min_image L card
    ⟨J,(memL _).mpr ⟨hne,hiJ,gap⟩⟩
  obtain ⟨ne,hs,df⟩ := (memL S).mp hS
  have pos := card_pos.mpr ne
  obtain ⟨u,hu⟩ := ne
  obtain ⟨B,hB,nB⟩ := exists_subset_card_eq (min_le_right d (nb G S).card)
  refine ⟨insert u B,?_,by have := card_insert_le u B; omega⟩
  intro I hi hc dis
  have empty : S ∩ I = ∅ := by
    by_contra! h
    have hsi : G.IsIndepSet (↑(S ∩ I) : Set V) :=
      fun _ hx _ hy hn => hs (mem_inter.mp hx).1 (mem_inter.mp hy).1 hn
    have ha := minS (S ∩ I) ((memL _).mpr
      ⟨h,hsi,inherit G hs hi hc df⟩)
    have eq := eq_of_subset_of_card_le inter_subset_left ha
    exact disjoint_left.mp dis ((inter_eq_left.mp eq) hu) (mem_insert_self _ _)
  have e := exchange G hs hi hc
  rw [empty,card_empty,zero_add] at e
  have sub : B ⊆ nb G S \ I := by
    intro x hx
    exact mem_sdiff.mpr ⟨hB hx,fun xi => disjoint_left.mp dis xi (mem_insert_of_mem hx)⟩
  have b := card_le_card sub
  have a := card_sdiff_add_card_inter (nb G S) I
  omega

theorem endpoint [Nonempty V] :
    ∃ P : Finset V, HitsMax G P ∧
      P.card ≤ (Fintype.card V + 1 - 2 * G.indepNum) + 1 := by
  obtain ⟨J,hJ⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have pos : 0 < Fintype.card V := Fintype.card_pos
  have a := hJ.card_eq
  have b := card_le_univ (J ∪ nb G J)
  rw [card_union_of_disjoint (avoid_nb G hJ.isIndepSet)] at b
  have nJ : J.Nonempty := by
    obtain ⟨u⟩ := ‹Nonempty V›
    have hu : G.IsIndepSet (↑({u} : Finset V) : Set V) := by
      intro x hx y hy ne
      simp only [mem_coe,mem_singleton] at hx hy
      exact False.elim (ne (hx.trans hy.symm))
    have h1 := hu.card_le_indepNum
    rw [card_singleton] at h1
    exact card_pos.mp (by omega)
  exact local_bound G nJ hJ.isIndepSet _ (by omega)

/--
---
conclusion: Lax490680.Endpoint.endpoint
---
Choose a minimal nonempty independent set whose neighbourhood has small
excess over its size. A maximum independent set contains it or avoids it.
In the latter case the maximum set misses few of its neighbours.
-/
theorem small_cover {X : Type} [Fintype X] (H : SimpleGraph X) [Nonempty X] :
    ∃ P : Finset X, HitsMax H P ∧
      P.card ≤ (Fintype.card X + 1 - 2 * H.indepNum) + 1 := by
  classical
  exact endpoint H

end MaximumTransversals.Endpoint
