/-
The two starting blocks of the nested construction. The ground graph
comes from the finite quadratic array and one extra clique. Both copies
are bare. The smaller target is enforced by joining the extra cliques.
-/
import Lax490680Proofs.CapBase
import Lax490680Proofs.Vol
import Lax490680Proofs.NestTransfer
import Lax490680Proofs.InterferenceSeed
import Lax490680Proofs.Endpoint

namespace Lax490680Proofs

open Finset
open scoped Classical
namespace Slots
open MaximumTransversals.Interference.Adjustment

namespace First
variable {Q : Type} (Γ : SimpleGraph Q) (C : Finset Q) (b : Bool)

/-- Switch b controls exactly the join between the two copies of C. -/
def graph : SimpleGraph (Bool × Q) where
  Adj x y := (x.1 = y.1 ∧ Γ.Adj x.2 y.2) ∨
    (b = true ∧ x.1 ≠ y.1 ∧ x.2 ∈ C ∧ y.2 ∈ C)
  symm := by
    constructor
    rintro x y (⟨eq,a⟩ | ⟨hb,ne,hx,hy⟩)
    · exact Or.inl ⟨eq.symm,a.symm⟩
    · exact Or.inr ⟨hb,ne.symm,hy,hx⟩
  loopless := by
    constructor
    rintro x (⟨_,e⟩ | ⟨_,ne,_⟩)
    · exact e.ne rfl
    · exact ne rfl

variable {Γ C} {L s : ℕ}

theorem cap (o : Options Γ C L s) : (graph Γ C b).indepNum ≤ 2*s - b.toNat := by
  obtain ⟨J,hJ⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := graph Γ C b)
  rw [← hJ.card_eq]
  have safe := safe_of_ind hJ.isIndepSet
  let f : Bool × Q → Q := Prod.snd
  let X (i : Bool) := J.filter (fun x => x.1 = i)
  let A (i : Bool) := (X i).image f
  have count (i : Bool) : (A i).card = (X i).card := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  have ok (i : Bool) : Safe Γ (A i) := by
    intro x hx y hy edge
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact safe _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
      (Or.inl ⟨(mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm,edge⟩)
  have total : J.card = (A true).card + (A false).card := by
    rw [count,count]
    have eq := card_eq_sum_card_fiberwise (s := J) (t := (univ : Finset Bool))
      (f := Prod.fst) (fun _ _ => mem_univ _)
    rw [Fintype.sum_bool] at eq
    exact eq
  have ht := o.cap (A true) (ok true).ind
  have hf := o.cap (A false) (ok false).ind
  cases b with
  | false => change J.card ≤ 2*s - 0; omega
  | true =>
    have off : Disjoint (A true) C ∨ Disjoint (A false) C := by
      by_cases h : Disjoint (A true) C
      · exact Or.inl h
      obtain ⟨x,hx,cx⟩ := not_disjoint_iff.mp h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      right
      apply disjoint_left.mpr
      intro y hy cy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      have ne : u.1 ≠ v.1 := by rw [(mem_filter.mp hu).2,(mem_filter.mp hv).2]; decide
      exact safe _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1 (Or.inr ⟨rfl,ne,cx,cy⟩)
    change J.card ≤ 2*s - 1
    rcases off with h|h
    · have := o.off _ (ok true).ind h
      omega
    · have := o.off _ (ok false).ind h
      omega

theorem sturdy (o : Options Γ C (2*L) s) :
    ∀ E : Finset (Bool × Q), ¬E.Nonempty → ∀ U : Finset (Bool × Q), U.card ≤ 2*L →
    ∃ J : Finset (Bool × Q), (graph Γ C b).IsIndepSet (↑J : Set (Bool × Q)) ∧
      J.card = 2*s - b.toNat ∧ ∀ x ∈ J, x ∉ E ∧ x ∉ U := by
  intro E good U few
  let D := U.image Prod.snd
  have small : D.card ≤ 2*L := card_image_le.trans few
  obtain ⟨A,indA,sizeA,avoidA⟩ := o.full D small
  have second : ∃ B : Finset Q, Γ.IsIndepSet B ∧ B.card + b.toNat = s ∧
      Disjoint B D ∧ (b = true → Disjoint B C) := by
    cases b
    · obtain ⟨B,h,k,d⟩ := o.full D small
      exact ⟨B,h,k,d,fun h => Bool.false_ne_true h |>.elim⟩
    · obtain ⟨B,h,k,d,e⟩ := o.reduced D small
      exact ⟨B,h,k,d,fun _ => e⟩
  obtain ⟨B,indB,sizeB,avoidB,off⟩ := second
  let f (i : Bool) (x : Q) : Bool × Q := (i,x)
  have inj (i : Bool) : Function.Injective (f i) := fun _ _ h =>
    congrArg Prod.snd h
  have sep : Disjoint (A.image (f false)) (B.image (f true)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,h⟩ := mem_image.mp hy
    exact Ne.symm Bool.false_ne_true (congrArg Prod.fst h)
  refine ⟨A.image (f false) ∪ B.image (f true),?_,?_,?_⟩
  · apply Safe.ind
    intro x hx y hy edge
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy <;>
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx <;> obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    · exact (safe_of_ind indA) _ hu _ hv
        (edge.resolve_right fun h => h.2.1 rfl).2
    · obtain ⟨hb,_,_,hv'⟩ := edge.resolve_left fun h => Bool.false_ne_true h.1
      exact disjoint_left.mp (off hb) hv hv'
    · obtain ⟨hb,_,hu',_⟩ := edge.resolve_left fun h => Ne.symm Bool.false_ne_true h.1
      exact disjoint_left.mp (off hb) hu hu'
    · exact (safe_of_ind indB) _ hu _ hv
        (edge.resolve_right fun h => h.2.1 rfl).2
  · rw [card_union_of_disjoint sep,card_image_of_injective _ (inj false),
      card_image_of_injective _ (inj true)]
    omega
  · intro x hx
    refine ⟨fun h => good ⟨_,h⟩,fun h => ?_⟩
    have mem : x.2 ∈ D := mem_image.mpr ⟨x,h,rfl⟩
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact disjoint_left.mp avoidA hu mem
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact disjoint_left.mp avoidB hu mem

end First

/-- No additional vertex classes are required after realization. -/
theorem FrameSize.finish {γ c β : ℝ} {a v y q s k p x : ℕ}
    (f : FrameSize γ v y a q k p x) (b : BlockSize γ v a q s)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : 0 < c) (reserve : (1+2*γ)*(2*c) ≤ 1)
    (order : Fintype.card V = p*a+q*x) (target : G.indepNum = k)
    (strong : ∀ P, MaximumTransversals.HitsMax G P → β*↑(p*a+q*x : ℕ) ≤ P.card) :
    Nested.Unpadded c β k := by
  refine ⟨V,inferInstance,G,?_,target,?_⟩
  · rw [order]
    apply (mul_le_mul_of_nonneg_left f.dense hc.le).trans
    have le : c*((1+γ+eps v)*2) ≤ 1 := by
      nlinarith only [reserve,mul_le_mul_of_nonneg_left b.slack hc.le]
    nlinarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · rwa [order]

end Slots
