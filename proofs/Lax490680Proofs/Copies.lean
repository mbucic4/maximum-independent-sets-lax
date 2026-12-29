/-
Complete joins and exact padding. A lower bound proportional to
the order at a single graph of each optimum k suffices for all
larger orders, losing at most a factor two.
-/
import Lax490680Proofs.Avoidance
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.Copies

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev W (V : Type) (t r : ℕ) := (Fin t × V) ⊕ Fin r
variable (G : SimpleGraph V) (t r : ℕ)

def relation : W V t r → W V t r → Prop
  | .inl (i,x), .inl (j,y) => i ≠ j ∨ G.Adj x y
  | _, _ => True

def graph : SimpleGraph (W V t r) where
  Adj v w := v ≠ w ∧ relation G t r v w
  symm := by
    constructor
    intro v w h
    refine ⟨Ne.symm h.1,?_⟩
    obtain (⟨i,x⟩|u) := v <;> obtain (⟨j,y⟩|z) := w
    · exact h.2.imp Ne.symm SimpleGraph.Adj.symm
    all_goals trivial
  loopless := ⟨fun _ h => h.1 rfl⟩

def inc (i : Fin t) : V ↪ W V t r := ⟨fun x => .inl (i,x), by
    intro x y he
    simpa using he⟩
omit [DecidableEq V] in
lemma order : Fintype.card (W V t r) = t * Fintype.card V + r := by
  simp [W,Fintype.card_prod,Fintype.card_sum]

def part (S : Finset (W V t r)) (i : Fin t) : Finset V :=
  univ.filter (fun x => Sum.inl (i,x) ∈ S)

omit [Fintype V] [DecidableEq V] in
lemma lift (i : Fin t) {S : Finset V} (hs : G.IsIndepSet (S : Set V)) :
    (graph G t r).IsIndepSet (↑(S.map (inc t r i)) : Set (W V t r)) := by
  intro u hu v hv ne h
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  rcases h.2 with he|adj
  · exact he rfl
  · exact hs hx hy adj.ne adj

lemma restrict (i : Fin t) {S : Finset (W V t r)}
    (hs : (graph G t r).IsIndepSet (S : Set (W V t r))) :
    G.IsIndepSet (↑(part t r S i) : Set V) := by
  intro x hx y hy ne adj
  have n : (Sum.inl (i,x) : W V t r) ≠ .inl (i,y) := by simp [ne]
  exact hs (mem_filter.mp hx).2 (mem_filter.mp hy).2 n ⟨n,Or.inr adj⟩

lemma cap (k : 1 ≤ G.indepNum) {S : Finset (W V t r)}
    (hs : (graph G t r).IsIndepSet (S : Set (W V t r))) :
    S.card ≤ G.indepNum := by
  by_cases ne : S.Nonempty
  · obtain ⟨(⟨i,x⟩|u),hx⟩ := ne
    · have sub : S ⊆ (part t r S i).map (inc t r i) := by
        rintro (⟨j,y⟩|v) hy
        · have eq : i = j := by
            by_contra ng
            have nn : (Sum.inl (i,x) : W V t r) ≠ .inl (j,y) := by simp [ng]
            exact hs hx hy nn ⟨nn,Or.inl ng⟩
          subst j
          exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
        · exact False.elim (hs hx hy (by simp) ⟨by simp,True.intro⟩)
      refine (card_le_card sub).trans ?_
      rw [card_map]
      exact (restrict G t r i hs).card_le_indepNum
    · have sub : S ⊆ {Sum.inr u} := by
        intro w hw
        apply mem_singleton.mpr
        by_contra n
        apply hs hx hw (Ne.symm n)
        exact ⟨Ne.symm n,by cases w <;> trivial⟩
      exact (card_le_card sub).trans (by simpa using k)
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem number (tc : 0 < t) (k : 1 ≤ G.indepNum) :
    (graph G t r).indepNum = G.indepNum := by
  obtain ⟨S,hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := graph G t r)
  apply le_antisymm
  · rw [← hs.card_eq]
    exact cap G t r k hs.isIndepSet
  obtain ⟨J,hj⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have a := (lift G t r ⟨0,tc⟩ hj.isIndepSet).card_le_indepNum
  rwa [card_map,hj.card_eq] at a

lemma part_hits (tc : 0 < t) (k : 1 ≤ G.indepNum)
    {D : Finset (W V t r)} (hd : HitsMax (graph G t r) D) (i : Fin t) :
    HitsMax G (part t r D i) := by
  intro I hi hc dis
  apply hd (I.map (inc t r i)) (lift G t r i hi)
  · rw [card_map,hc,number G t r tc k]
  apply disjoint_left.mpr
  intro w hw h
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
  exact disjoint_left.mp dis hx (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma part_sum (D : Finset (W V t r)) :
    ∑ i : Fin t, (part t r D i).card ≤ D.card := by
  let L (i : Fin t) := (part t r D i).map (inc t r i)
  have sep : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint L := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro w wi wj
    obtain ⟨x,_,rfl⟩ := mem_map.mp wi
    obtain ⟨y,_,eq⟩ := mem_map.mp wj
    change (Sum.inl (j,y) : W V t r) = Sum.inl (i,x) at eq
    exact ne (congrArg Prod.fst (Sum.inl.inj eq.symm))
  have sub : univ.biUnion L ⊆ D := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hv).2
  have b := card_le_card sub
  rw [card_biUnion sep] at b
  simpa [L] using b

theorem hits (tc : 0 < t) (k : 1 ≤ G.indepNum) (b : ℝ)
    (strong : ∀ F, HitsMax G F → b * Fintype.card V ≤ (F.card : ℝ))
    {D : Finset (W V t r)} (hd : HitsMax (graph G t r) D) :
    b * (t * (Fintype.card V : ℝ)) ≤ D.card := by
  calc
    _ = ∑ _i : Fin t, b * Fintype.card V := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ ∑ i : Fin t, ((part t r D i).card : ℝ) :=
      sum_le_sum (fun i _ => strong _ (part_hits G t r tc k hd i))
    _ ≤ D.card := by exact_mod_cast part_sum t r D

/-- The order can be prescribed arbitrarily above the original order. -/
theorem extend_order [Nonempty V] (k : 1 ≤ G.indepNum)
    (N : ℕ) (fits : Fintype.card V ≤ N) (b : ℝ) (bp : 0 ≤ b)
    (strong : ∀ F, HitsMax G F → b * Fintype.card V ≤ (F.card : ℝ)) :
    ∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U),
      Fintype.card U = N ∧ H.indepNum = G.indepNum ∧
        ∀ F, HitsMax H F → b/2 * N ≤ (F.card : ℝ) := by
  let n := Fintype.card V
  let a := N / n
  let z := N % n
  have pos : 0 < n := Fintype.card_pos
  have ap : 1 ≤ a := (Nat.le_div_iff_mul_le pos).mpr (by simpa using fits)
  have eq : a * n + z = N := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have half : N ≤ 2 * (a * n) := by
    have low : n ≤ a * n := by simpa using Nat.mul_le_mul_right n ap
    have small : z < n := Nat.mod_lt _ pos
    omega
  refine ⟨W V a z,inferInstance,graph G a z,(order a z).trans eq,number G a z ap k,?_⟩
  intro F hf
  have h : (N : ℝ) ≤ 2 * (a * (Fintype.card V : ℝ)) := by exact_mod_cast half
  apply le_trans _ (hits G a z ap k b strong hf)
  linarith [mul_le_mul_of_nonneg_left h bp]

end MaximumTransversals.Copies
