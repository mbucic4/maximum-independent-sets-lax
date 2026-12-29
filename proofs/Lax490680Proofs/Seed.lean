/-
A finite high-density seed. A separating family of arrays of edges
gives the graph, and quadratic evaluation supplies such arrays.

Satisfaction here refers to literal maximum independent sets of a
finite simple graph, after any allowed set of deleted vertices.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.Seed

variable {X E B A : Type} [Fintype X] [Fintype E] [Fintype B] [Fintype A]
  [DecidableEq X] [DecidableEq E] [DecidableEq B] [DecidableEq A]

abbrev Vertex (X E B A : Type) := (X × Bool) ⊕ (E × B × Bool × A)
abbrev Layout (X E B A : Type) := E → (X ≃ B × A × A)

def edge (x : X) (i : Bool) : Vertex X E B A := Sum.inl (x,i)
def aux (e : E) (b : B) (i : Bool) (a : A) : Vertex X E B A := Sum.inr (e,b,i,a)

variable (L : Layout X E B A)

def bucket (e : E) (x : X) : B := (L e x).1
def axis (e : E) (x : X) (i : Bool) : A := if i then (L e x).2.2 else (L e x).2.1

def conflict : Vertex X E B A → Vertex X E B A → Prop
  | .inl (x,_), .inl (y,_) => x = y
  | .inl (x,i), .inr (e,b,j,a) => i = j ∧ bucket L e x = b ∧ axis L e x i = a
  | .inr (e,b,j,a), .inl (x,i) => i = j ∧ bucket L e x = b ∧ axis L e x i = a
  | .inr (e,b,i,_), .inr (f,c,j,_) => e ≠ f ∨ b = c ∧ i = j

def G : SimpleGraph (Vertex X E B A) where
  Adj v w := v ≠ w ∧ conflict L v w
  symm := by
    constructor
    intro v w h
    refine ⟨Ne.symm h.1,?_⟩
    have c := h.2
    obtain (⟨x,i⟩|⟨e,b,i,a⟩) := v <;> obtain (⟨y,j⟩|⟨f,d,j,t⟩) := w <;>
      simp only [conflict] at * <;> first | exact c | exact c.symm |
         exact c.imp Ne.symm (fun p => ⟨p.1.symm,p.2.symm⟩)
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableEq X] [DecidableEq E] [DecidableEq B] [DecidableEq A] in
theorem order : Fintype.card (Vertex X E B A) =
    Fintype.card X * 2 + Fintype.card E * (Fintype.card B * (2 * Fintype.card A)) := by
  simp [Vertex, Fintype.card_sum, Fintype.card_prod]

def label : E × B × Bool × A → B × Bool := fun p => (p.2.1,p.2.2.1)

omit [Fintype X] [Fintype A] [Fintype E] [DecidableEq X] [DecidableEq A] [DecidableEq E] in
lemma split_aux (Q : Finset (B × Bool)) :
    Q.card ≤ Fintype.card B +
      (univ.filter (fun b => (b,false) ∈ Q ∧ (b,true) ∈ Q)).card := by
  let Z := univ.filter (fun b => (b,false) ∈ Q ∧ (b,true) ∈ Q)
  have covers : Set.MapsTo Prod.fst (↑Q : Set (B × Bool)) (↑(univ : Finset B)) :=
    fun _ _ => mem_univ _
  calc
    Q.card = ∑ b : B, (Q.filter (fun t => t.1 = b)).card :=
      card_eq_sum_card_fiberwise covers
    _ ≤ ∑ b : B, (1 + if b ∈ Z then 1 else 0) := by
      apply sum_le_sum
      intro b _
      by_cases both : b ∈ Z
      · have sub : Q.filter (fun t => t.1 = b) ⊆ {(b,false),(b,true)} := by
          rintro ⟨c,i⟩ h
          have eq : c = b := (mem_filter.mp h).2
          subst c
          cases i <;> simp
        have bound := card_le_card sub
        rw [if_pos both]
        simpa using bound
      · rw [if_neg both,Nat.add_zero,card_le_one]
        rintro ⟨c,i⟩ h ⟨d,j⟩ k
        have hc : c = b := (mem_filter.mp h).2
        have hd : d = b := (mem_filter.mp k).2
        subst c d
        have hi := (mem_filter.mp h).1
        have hj := (mem_filter.mp k).1
        cases i <;> cases j <;> first | rfl |
          exact False.elim (both (mem_filter.mpr ⟨mem_univ _,hi,hj⟩)) |
          exact False.elim (both (mem_filter.mpr ⟨mem_univ _,hj,hi⟩))
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem _ Z (fun _ => 1), univ_inter,
        sum_const, sum_const, smul_eq_mul, smul_eq_mul, Nat.mul_one, Nat.mul_one,
        card_univ]

omit [Fintype A] [Fintype E] [DecidableEq E] [DecidableEq A] in
lemma upper [Nonempty X] [Nonempty E] [Nonempty A] (S : Finset (Vertex X E B A))
    (ind : (G L).IsIndepSet (↑S : Set _)) :
    S.card ≤ Fintype.card X + Fintype.card B := by
  let D := S.toLeft.image Prod.fst
  let Q := S.toRight.image label
  let Z := univ.filter (fun b => (b,false) ∈ Q ∧ (b,true) ∈ Q)
  have dataCount : D.card = S.toLeft.card := by
    apply card_image_iff.mpr
    intro x hx y hy eq
    by_contra ne
    exact ind (mem_toLeft.mp hx) (mem_toLeft.mp hy) (fun h => ne (Sum.inl.inj h))
      ⟨fun h => ne (Sum.inl.inj h),eq⟩
  have auxCount : Q.card = S.toRight.card := by
    apply card_image_iff.mpr
    rintro ⟨e,b,i,a⟩ h ⟨f,c,j,d⟩ k eq
    by_contra ne
    have diff : (aux e b i a : Vertex X E B A) ≠ aux f c j d :=
      fun h => ne (Sum.inr.inj h)
    exact ind (mem_toRight.mp h) (mem_toRight.mp k) diff
      ⟨diff,Or.inr (Prod.mk.inj eq)⟩
  have missed : ∀ b ∈ Z, ∃ x ∈ (univ : Finset X) \ D,
      ∃ e, bucket L e x = b ∧ ∃ a, (e,b,false,a) ∈ S.toRight := by
    intro b hb
    obtain ⟨r,c⟩ := (mem_filter.mp hb).2
    obtain ⟨⟨e,b₁,i,a⟩,ha,eq⟩ := mem_image.mp r
    obtain ⟨⟨f,b₂,j,d⟩,hd,eqq⟩ := mem_image.mp c
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (b₁,i) = (b,false) from eq)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (b₂,j) = (b₁,true) from eqq)
    have ef : e = f := by
      by_contra ne
      have diff : (aux e b₂ false a : Vertex X E B A) ≠ aux f b₂ true d := by
        simp [aux]
      exact ind (mem_toRight.mp ha) (mem_toRight.mp hd) diff ⟨diff,Or.inl ne⟩
    subst f
    let x := (L e).symm (b₂,a,d)
    have h : L e x = (b₂,a,d) := Equiv.apply_symm_apply _ _
    refine ⟨x,mem_sdiff.mpr ⟨mem_univ _,?_⟩,e,congrArg Prod.fst h,a,ha⟩
    intro occupied
    obtain ⟨⟨y,i⟩,hy,eqy⟩ := mem_image.mp occupied
    change y = x at eqy
    subst y
    cases i
    · exact ind (mem_toLeft.mp hy) (mem_toRight.mp ha) (by simp)
        ⟨by simp,by simp [conflict,bucket,axis,h]⟩
    · exact ind (mem_toLeft.mp hy) (mem_toRight.mp hd) (by simp)
        ⟨by simp,by simp [conflict,bucket,axis,h]⟩
  choose! x hx e he a ha using missed
  have missing : Z.card ≤ ((univ : Finset X) \ D).card := by
    refine card_le_card_of_injOn x (fun b hb => hx b hb) ?_
    intro b hb c hc eq
    have ec : e b = e c := by
      by_contra diff
      have ne : (aux (e b) b false (a b) : Vertex X E B A) ≠
          aux (e c) c false (a c) := by simp [aux,diff]
      exact ind (mem_toRight.mp (ha b hb)) (mem_toRight.mp (ha c hc)) ne
        ⟨ne,Or.inl diff⟩
    rw [← he b hb,← he c hc,eq,ec]
  have estimate : Q.card ≤ Fintype.card B + Z.card := split_aux Q
  have all := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ] at all
  have parts : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  omega

/- Given any unspoiled separating parameter, construct the
independent set by removing one entire edge per bucket. -/
omit [Fintype A] [Fintype E] in
lemma realize [Nonempty X] (P : Finset (Vertex X E B A))
    (e : E) (free : e ∉ P.toRight.image Prod.fst)
    (sep : Set.InjOn (bucket L e) (↑(P.toLeft.image Prod.fst) : Set X)) :
    ∃ S : Finset (Vertex X E B A), (G L).IsIndepSet (↑S : Set _) ∧
      Disjoint S P ∧ S.card = Fintype.card X + Fintype.card B := by
  let A0 := P.toLeft.image Prod.fst
  let chooseEdge := Function.invFunOn (bucket L e) (↑A0 : Set X)
  let r (b : B) (i : Bool) := axis L e (chooseEdge b) i
  let pivot (b : B) := (L e).symm (b,r b false,r b true)
  have piv (b : B) : L e (pivot b) = (b,r b false,r b true) :=
    Equiv.apply_symm_apply _ _
  have inj : Function.Injective pivot := by
    intro b c eq
    have := congrArg (L e) eq
    rw [piv,piv] at this
    exact (Prod.mk.inj this).1
  let covered := univ.image pivot
  have covers : A0 ⊆ covered := by
    intro x hx
    have h : chooseEdge (bucket L e x) = x := sep.leftInvOn_invFunOn hx
    refine mem_image.mpr ⟨bucket L e x,mem_univ _,(L e).injective ?_⟩
    rw [piv]
    simp only [r,h]
    simp [axis,bucket]
  let keep := univ \ covered
  let endpoint (x : X) : Bool := decide (axis L e x false = r (bucket L e x) false)
  have escapes (x : X) (hx : x ∈ keep) :
      axis L e x (endpoint x) ≠ r (bucket L e x) (endpoint x) := by
    by_cases h : axis L e x false = r (bucket L e x) false
    · have eq : endpoint x = true := decide_eq_true h
      rw [eq]
      intro k
      apply (mem_sdiff.mp hx).2
      refine mem_image.mpr ⟨bucket L e x,mem_univ _,(L e).injective ?_⟩
      rw [piv,←h,←k]
      simp [axis,bucket]
    · simp [endpoint,h]
  let D := keep.image (fun x => (x,endpoint x))
  let R := (univ : Finset (B × Bool)).image (fun t => (e,t.1,t.2,r t.1 t.2))
  refine ⟨D.disjSum R,?_,?_,?_⟩

  · have mixed (p : X × Bool) (hp : p ∈ D) (q : E × B × Bool × A) (hq : q ∈ R) :
        ¬conflict L (.inl p) (.inr q) := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp hq
      rintro ⟨hi,hb,ha⟩
      exact escapes x hx (ha.trans (by rw [hi,hb]))
    intro v hv w hw ne adj
    obtain (p|q) := v <;> obtain (t|u) := w
    · obtain ⟨x,_,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hv)
      obtain ⟨y,_,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hw)
      have eq : x = y := adj.2
      exact ne (by rw [eq])
    · exact mixed _ (inl_mem_disjSum.mp hv) _ (inr_mem_disjSum.mp hw) adj.2
    · exact mixed _ (inl_mem_disjSum.mp hw) _ (inr_mem_disjSum.mp hv) ((G L).symm.symm _ _ adj).2
    · obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hv)
      obtain ⟨⟨c,j⟩,_,rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hw)
      have split : e ≠ e ∨ b = c ∧ i = j := adj.2
      obtain ⟨rfl,rfl⟩ := split.resolve_left (by simp)
      exact ne rfl
  · rw [disjoint_left]
    intro v hv hp
    obtain (p|q) := v
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hv)
      exact (mem_sdiff.mp hx).2 (covers (mem_image.mpr ⟨_,mem_toLeft.mpr hp,rfl⟩))
    · obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hv)
      exact free (mem_image.mpr ⟨_,mem_toRight.mpr hp,rfl⟩)
  · have d : D.card = keep.card :=
      card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have a : R.card = Fintype.card B * 2 := by
      unfold R
      rw [card_image_of_injective,card_univ,Fintype.card_prod,Fintype.card_bool]
      rintro ⟨b,i⟩ ⟨c,j⟩ eq
      simp only [Prod.mk.injEq] at *
      exact ⟨eq.2.1,eq.2.2.1⟩
    have z : covered.card = Fintype.card B := by
      unfold covered
      rw [card_image_of_injective _ inj,card_univ]
    have split : keep.card + covered.card = (univ : Finset X).card :=
      card_sdiff_add_card_eq_card (subset_univ _)
    rw [card_univ] at split
    rw [card_disjSum,d,a]
    omega

/- A convenient way to count pairs without choosing an ordering. -/
omit [DecidableEq E] [Fintype X] [Fintype E] in
lemma avoid_collisions (D : Finset X) (F : X → X → Finset E)
    (diag : ∀ x, F x x = ∅)
    (sym : ∀ x y, F x y = F y x)
    (small : ∀ x y, (F x y).card ≤ 2) :
    ∃ Bad : Finset E, Bad.card + D.card ≤ D.card * D.card ∧
       ∀ x ∈ D, ∀ y ∈ D, F x y ⊆ Bad := by
  classical
  let pairs := D ×ˢ D
  let B := pairs.biUnion (fun p => F p.1 p.2)
  let inc (e : E) := pairs.filter (fun p => e ∈ F p.1 p.2)
  have lower (e : E) (he : e ∈ B) : 2 ≤ (inc e).card := by
    obtain ⟨⟨x,y⟩,hp,h⟩ := mem_biUnion.mp he
    change e ∈ F x y at h
    have ne : x ≠ y := by
      intro eq
      subst y
      simp [diag] at h
    have xy : (x,y) ∈ inc e := mem_filter.mpr ⟨hp,h⟩
    have yx : (y,x) ∈ inc e := by
      apply mem_filter.mpr
      refine ⟨mem_product.mpr (mem_product.mp hp).symm,?_⟩
      change e ∈ F y x
      rwa [sym]
    by_contra! contra
    exact ne (Prod.mk.inj (card_le_one.mp (by omega) _ xy _ yx)).1
  refine ⟨B,?_,fun x hx y hy e he =>
    mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,he⟩⟩
  have dbl : 2*B.card ≤ (D.card * D.card - D.card)*2 := by
    calc
      _ = ∑ _e ∈ B, 2 := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
      _ ≤ ∑ e ∈ B, (inc e).card := sum_le_sum lower
      _ = ∑ p ∈ pairs, (B.filter (fun e => e ∈ F p.1 p.2)).card := by
        unfold inc
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ p ∈ pairs, if p.1 = p.2 then 0 else 2 := by
        apply sum_le_sum
        rintro ⟨x,y⟩ _
        by_cases eq : x = y
        · simp [eq,diag]
        · simpa [eq] using (card_le_card (show B.filter (fun e => e ∈ F x y) ⊆ F x y from
            fun e he => (mem_filter.mp he).2)).trans (small x y)
      _ = _ := by
        have h : pairs.filter (fun p => p.1 = p.2) = D.image (fun i => (i,i)) := by
          ext ⟨x,y⟩
          simp [pairs]
          grind
        have cc := card_filter_add_card_filter_not (s := pairs) (fun p => p.1 = p.2)
        rw [h,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at cc
        have eq : pairs.card = D.card * D.card := card_product _ _
        rw [sum_ite, sum_const_zero,zero_add,sum_const,smul_eq_mul]
        omega
  have self : D.card ≤ D.card * D.card := Nat.le_mul_self _
  omega

/-- Every deletion of at most h vertices misses a maximum independent set. -/
theorem avoids [Nonempty X] [Nonempty E] [Nonempty A] {h : ℕ}
    (size : h*h < Fintype.card E)
    (collision : ∀ x y, x ≠ y →
      (univ.filter (fun e => bucket L e x = bucket L e y)).card ≤ 2)
    (P : Finset (Vertex X E B A)) (few : P.card ≤ h) :
    ∃ S : Finset (Vertex X E B A), (G L).IsIndepSet (↑S : Set _) ∧
      Disjoint S P ∧ S.card = (G L).indepNum ∧ S.card = Fintype.card X + Fintype.card B := by
  let F (x y : X) := if x = y then (∅ : Finset E) else
    univ.filter (fun e => bucket L e x = bucket L e y)
  let D := P.toLeft.image Prod.fst
  let U := P.toRight.image Prod.fst
  have sm : ∀ x y, (F x y).card ≤ 2 := by
    intro x y
    by_cases h : x = y
    · simp [F,h]
    · simpa [F,h] using collision x y h
  have sym : ∀ x y, F x y = F y x := by
    intro x y
    simp [F,eq_comm (a := x),eq_comm (a := bucket L _ x)]
  obtain ⟨Bad,count,all⟩ := avoid_collisions D F (by simp [F]) sym sm
  have pieces : D.card ≤ P.toLeft.card := card_image_le
  have auxs : U.card ≤ P.toRight.card := card_image_le
  have split : P.toLeft.card + P.toRight.card = P.card := card_toLeft_add_card_toRight
  have bound : (Bad ∪ U).card < (univ : Finset E).card := by
    have := card_union_le Bad U
    have dd : D.card ≤ h := by omega
    rw [card_univ]
    by_cases small : h = 0
    · have hD : D.card = 0 := by omega
      rw [hD] at count
      rw [small] at size
      omega
    nlinarith [Nat.mul_le_mul_right h dd, Nat.mul_le_mul_right D.card dd]
  obtain ⟨e,_,free⟩ := exists_mem_notMem_of_card_lt_card bound
  simp only [mem_union,not_or] at free
  have sep : Set.InjOn (bucket L e) (↑D : Set X) := by
    intro x hx y hy eq
    by_contra ne
    exact free.1 (all x hx y hy (show e ∈ F x y by simp [F,ne,eq]))
  obtain ⟨S,ind,dis,card⟩ := realize L P e free.2 sep
  refine ⟨S,ind,dis,le_antisymm ind.card_le_indepNum ?_,card⟩
  obtain ⟨T,ht⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G L)
  rw [←ht.card_eq,card]
  exact upper L T ht.isIndepSet

section Field
variable {F : Type} [Field F]

def arrays (p : E → F) : Layout (F × F × F) E F F :=
  fun e =>
    { toFun := fun x => ((p e)^2 * x.1 + (p e) * x.2.1 + x.2.2, x.1,x.2.1)
      invFun := fun b => (b.2.1,b.2.2,b.1 - ((p e)^2*b.2.1+(p e)*b.2.2))
      left_inv := by
        rintro ⟨x,y,z⟩
        simp
      right_inv := by
        rintro ⟨b,x,y⟩
        simp }

omit [DecidableEq E] [Fintype E] in
lemma equal_at_three {u v z u' v' z' a b c : F}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a^2*u + a*v + z = a^2*u' + a*v' + z')
    (hb : b^2*u + b*v + z = b^2*u' + b*v' + z')
    (hc : c^2*u + c*v + z = c^2*u' + c*v' + z') :
    (u,v,z) = (u',v',z') := by
  have p : (a+b)*(u-u') + (v-v') = 0 := by
    apply (mul_eq_zero.mp (show (a-b)*((a+b)*(u-u')+(v-v')) = 0 by
      linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr ab)
  have q : (a+c)*(u-u') + (v-v') = 0 := by
    apply (mul_eq_zero.mp (show (a-c)*((a+c)*(u-u')+(v-v')) = 0 by
      linear_combination ha - hc)).resolve_left (sub_ne_zero.mpr ac)
  have uu : u = u' :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show (b-c)*(u-u') = 0 by
      linear_combination p-q)).resolve_left (sub_ne_zero.mpr bc))
  subst u'
  have vv : v = v' := sub_eq_zero.mp (by simpa using p)
  subst v'
  have zz : z = z' := add_left_cancel ha
  rw [zz]

/-- The arrays in the finite graph construction of the manuscript.
The parameter injection can be any choice of more than h² field elements. -/
theorem finite_seed [Fintype F] [DecidableEq F] [Nonempty E]
    {h : ℕ} (size : h*h < Fintype.card E) (p : E → F) (inj : Function.Injective p)
    (P : Finset (Vertex (F × F × F) E F F)) (few : P.card ≤ h) :
    ∃ S : Finset (Vertex (F × F × F) E F F),
       (G (arrays p)).IsIndepSet (↑S : Set _) ∧ Disjoint S P ∧
       S.card = (G (arrays p)).indepNum ∧ S.card = Fintype.card F ^ 3 + Fintype.card F := by
  have eq : Fintype.card (F × F × F) = Fintype.card F ^ 3 := by
    rw [Fintype.card_prod,Fintype.card_prod]; ring
  rw [←eq]
  refine avoids (arrays p) size ?_ P few
  rintro ⟨u,v,z⟩ ⟨u',v',z'⟩ ne
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  exact ne (equal_at_three (inj.ne ab) (inj.ne ac) (inj.ne bc)
    (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2)
end Field
end MaximumTransversals.Seed
