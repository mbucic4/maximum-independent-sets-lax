import Lax490680Proofs.CapChart

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

open Board MaximumTransversals.Shuffles
variable {C W D A Y S K X : Type} {V : C → Prop} {s : C → ℕ} {r L t h price gap lim : ℕ}
    {col : A → Y} {ty : X → Y} {bad : Finset A → Prop} {G : Geo S C K Y}
    [Fintype C] [Fintype D] [Fintype A] [Fintype K] [Fintype X]

namespace Chart
variable {H : Chart G ty D}
    {F : ∀ c, Frame A Y D X col ty r L (s c)}
    {O : Outer G ty W D A V s t L price h}
    {base : Stock A Y col r L bad}
    {large : Fintype.card A ≤ 3*r} {span : ∀ c, Fintype.card D*r ≤ s c}
    {E : Finset ((C × D) ⊕ (K × X))} {w : W}
    {I : C → Finset X} {U : C → Finset D}

structure Picks (H : Chart G ty D)
    (F : ∀ c, Frame A Y D X col ty r L (s c))
    (O : Outer G ty W D A V s t L price h)
    (E : Finset ((C × D) ⊕ (K × X))) (w : W)
    (I : C → Finset X) (U : C → Finset D) : Prop where
  fit : O.fit w
  safe : ∀ c, Safe (F c).graph (I c)
  size : ∀ c, (I c).card + (U c).card*r = if c ∈ O.kept w then s c else 0
  useX : ∀ c x, x ∈ I c → c ∈ O.kept w
  useD : ∀ c d, d ∈ U c → c ∈ O.kept w
  exterior : ∀ c x, x ∈ I c → Sum.inr (H.put (O.schedule w) c x) ∉ E ∧
    ∀ j, O.active w j → ¬O.marks j (.inr (H.put (O.schedule w) c x))
  slot : ∀ c d, d ∈ U c → Sum.inl (c,H.core (O.schedule w) c d) ∉ E
  width : ∀ c d, d ∈ U c →
    ∃ M : Finset A, M.card ≤ L ∧ ∀ x ∈ I c, ∀ a, (F c).touch x d a → a ∈ M

def collection (H : Chart G ty D) (i : S) (I : C → Finset X) :=
  univ.biUnion (fun c => (I c).image (H.put i c))

def chosen (H : Chart G ty D) (i : S) (U : C → Finset D) (c : C) :=
  (U c).image (H.core i c)

omit [Fintype K] [Fintype X] [Fintype D] in
theorem fromCollection {i : S} {z : K × X} (hz : z ∈ H.collection i I) :
    ∃ c x, x ∈ I c ∧ H.put i c x = z := by
  obtain ⟨c,_,hx⟩ := mem_biUnion.mp hz
  exact ⟨c,mem_image.mp hx⟩

omit [Fintype K] [Fintype X] [Fintype D] in
theorem countCollection (H : Chart G ty D) (i : S) (I : C → Finset X) :
    (H.collection i I).card = ∑ c, (I c).card := by
  unfold collection
  rw [card_biUnion]
  · exact sum_congr rfl fun c _ => card_image_of_injective _ fun _ _ e => (H.inj e).2
  · intro c _ d _ ne
    apply disjoint_left.mpr
    intro z h g
    obtain ⟨_,_,a⟩ := mem_image.mp h
    obtain ⟨_,_,b⟩ := mem_image.mp g
    exact ne (H.inj (a.trans b.symm)).1

namespace Picks
variable (T : Picks H F O E w I U)
include T

omit [Fintype K] [Fintype X] in
theorem clearGraph : Safe (H.graph F) (H.collection (O.schedule w) I) := by
  intro z hz y hy e
  obtain ⟨i,c,x,x',adj,rfl,rfl⟩ := e
  obtain ⟨d,u,hu,inc⟩ := fromCollection hz
  obtain ⟨d',v,hv,inc'⟩ := fromCollection hy
  by_cases same : O.schedule w = i
  · subst i
    obtain ⟨rfl,rfl⟩ := H.inj inc
    obtain ⟨rfl,rfl⟩ := H.inj inc'
    exact T.safe _ _ hu _ hv adj
  exact (F c).proper _ _ adj (H.same_color same inc.symm inc'.symm)

omit [Fintype K] in
theorem input (base : Stock A Y col r L bad) (large : Fintype.card A ≤ 3*r)
    (span : ∀ c, Fintype.card D*r ≤ s c) :
    Input (H.assemble F O base large span) (2*L) w
      (H.collection (O.schedule w) I) (H.chosen (O.schedule w) U) := by
  refine ⟨T.clearGraph,?_,?_,?_⟩
  · have eq (c) : (H.chosen (O.schedule w) U c).card = (U c).card :=
      card_image_of_injective _ (H.core _ c).injective
    rw [countCollection,←sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) ((sum_filter (fun c => c ∈ O.kept w) s).symm.trans ?_)
    · intro c _
      change (I c).card + ∑ _ ∈ H.chosen (O.schedule w) U c, r = _
      rw [sum_const,nsmul_eq_mul,eq]
      exact T.size c
    · have he : univ.filter (fun c => c ∈ O.kept w) = O.kept w := by ext; simp
      rw [he]; exact O.total w
  · intro z hz
    obtain ⟨c,x,hx,rfl⟩ := fromCollection hz
    exact (T.exterior c x hx).2
  · intro c d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    have hc := T.useD c p hp
    obtain ⟨M,hm,hit⟩ := T.width c p hp
    obtain ⟨N,hn,mark⟩ := O.sparse w T.fit c hc (H.core (O.schedule w) c p)
    refine ⟨M ∪ N,(card_union_le _ _).trans (by omega),?_,?_⟩
    · intro z hz a hadj
      obtain ⟨i,x,q,e,hz',eq⟩ := hadj
      obtain ⟨d,y,hy,eq'⟩ := fromCollection hz
      have image := hz'.trans eq'.symm
      by_cases same : O.schedule w = i
      · subst i
        obtain ⟨rfl,rfl⟩ := H.inj image
        have := (H.core (O.schedule w) c).injective eq
        subst q
        exact mem_union_left _ (hit _ hy _ e)
      exact False.elim (H.foreign same image (O.allowed w T.fit c hc))
    · exact fun i hi a ha => mem_union_right _ (mark i hi a ha)
end Picks

end Chart

end
end Slots
