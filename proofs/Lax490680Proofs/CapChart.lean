import Lax490680Proofs.CapLift

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

open Board MaximumTransversals.Shuffles
variable {C W D A Y S K X : Type} {V : C → Prop} {s : C → ℕ} {r L t h price gap lim : ℕ}
    {col : A → Y} {ty : X → Y} {bad : Finset A → Prop} {G : Geo S C K Y}
    [Fintype C] [Fintype D] [Fintype A] [Fintype K] [Fintype X]

structure Chart (G : Geo S C K Y) (ty : X → Y) (D : Type) where
  core : S → C → Equiv.Perm D
  wing : S → C → Equiv.Perm X
  color : ∀ i c x, ty (wing i c x) = ty x

namespace Chart
variable (H : Chart G ty D)
    (F : ∀ c, Frame A Y D X col ty r L (s c))

def put (i : S) (c : C) (x : X) : K × X :=
  (G.lift i (ty x) c,H.wing i c x)

omit [Fintype C] [Fintype D] [Fintype K] [Fintype X] in
theorem put_col (i : S) (c : C) (x : X) : ty (H.put i c x).2 = ty x :=
  H.color i c x

omit [Fintype C] [Fintype D] [Fintype K] [Fintype X] in
theorem same {i j : S} {c d : C} {x y : X}
    (eq : H.put i c x = H.put j d y) :
    ty x = ty y ∧ G.lift i (ty x) c = G.lift j (ty y) d := by
  refine ⟨?_,congrArg Prod.fst eq⟩
  rw [←H.put_col i c x,eq,H.put_col]

omit [Fintype C] [Fintype D] [Fintype K] [Fintype X] in
theorem inj {i : S} {c d : C} {x y : X}
    (eq : H.put i c x = H.put i d y) : c = d ∧ x = y := by
  obtain ⟨e,he⟩ := H.same eq
  rw [←e] at he
  obtain rfl := G.inj i _ he
  exact ⟨rfl,(H.wing i c).injective (congrArg Prod.snd eq)⟩

omit [Fintype C] [Fintype D] [Fintype K] [Fintype X] in
theorem foreign {i j : S} {c d : C} {x y : X}
    (ne : i ≠ j) (eq : H.put j c x = H.put i d y) : ¬G.allowed i c := by
  obtain ⟨e,he⟩ := H.same eq
  rw [←e] at he
  exact G.clash i j c d _ ne he

omit [Fintype C] [Fintype D] [Fintype K] [Fintype X] in
theorem same_color {i j : S} {c d e : C} {x y u v : X}
    (ne : i ≠ j) (h : H.put j c x = H.put i d u) (k : H.put j c y = H.put i e v) :
    ty x = ty y := by
  obtain ⟨h₁,h₂⟩ := H.same h
  obtain ⟨k₁,k₂⟩ := H.same k
  rw [←h₁] at h₂
  rw [←k₁] at k₂
  exact G.same i j j c d e _ _ ne ne h₂ k₂

def graph : SimpleGraph (K × X) where
  Adj z z' := ∃ i c x y, (F c).graph.Adj x y ∧ H.put i c x = z ∧ H.put i c y = z'
  symm := by
    constructor
    rintro z z' ⟨i,c,x,y,e,h,g⟩
    exact ⟨i,c,y,x,e.symm,g,h⟩
  loopless := by
    constructor
    rintro z ⟨i,c,x,y,e,h,g⟩
    exact e.ne (H.inj (h.trans g.symm)).2

def touch (z : K × X) (c : C) (d : D) (a : A) :=
  ∃ i x p, (F c).touch x p a ∧ H.put i c x = z ∧ H.core i c p = d

local instance (K X : Type) : DecidableEq (K × X) := Classical.typeDecidableEq _

def pool (i : S) (c : C) := univ.image (H.put i c)

omit [Fintype C] [Fintype D] [Fintype K] in
theorem pool_mem (i : S) (c : C) (x : X) :
    (G.lift i (ty x) c,x) ∈ H.pool i c := by
  obtain ⟨y,rfl⟩ := (H.wing i c).surjective x
  exact mem_image.mpr ⟨y,mem_univ _,by rw [H.color]; rfl⟩

omit [Fintype C] [Fintype K] in
theorem limit (i : S) (c : C) (I : Finset (K × X)) (ok : Safe (H.graph F) I)
    (u : D → A → ℕ) (one : ∀ d a, u d a ≤ 4) (score : ∀ d, ∑ a, u d a ≤ r)
    (avoid : ∀ z ∈ I, ∀ d a, H.touch F z c d a → u d a = 0) :
    (I ∩ H.pool i c).card + ∑ d, ∑ a, u d a ≤ s c := by
  let J := univ.filter (fun x => H.put i c x ∈ I)
  have incl (x) (hx : x ∈ J) : H.put i c x ∈ I := (mem_filter.mp hx).2
  have inside : Safe (F c).graph J := fun x hx y hy e =>
    ok _ (incl _ hx) _ (incl _ hy) ⟨i,c,x,y,e,rfl,rfl⟩
  have pay := (F c).upper J inside (fun d => u (H.core i c d))
    (fun _ _ => one _ _) (fun _ => score _)
    (fun x hx d a he => avoid _ (incl _ hx) _ a ⟨i,x,d,he,rfl,rfl⟩)
  have sub : I ∩ H.pool i c ⊆ J.image (H.put i c) := by
    intro z hz
    obtain ⟨hi,hp⟩ := mem_inter.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have eq := Fintype.sum_equiv (H.core i c) (fun d => ∑ a, u (H.core i c d) a)
    (fun d => ∑ a, u d a) (fun _ => rfl)
  rw [←eq]
  exact (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _).trans pay

def assemble (O : Outer G ty W D A V s t L price h)
    (base : Stock A Y col r L bad) (large : Fintype.card A ≤ 3*r)
    (span : ∀ c, Fintype.card D*r ≤ s c) :
    Board O.toPlan col (ty ∘ Prod.snd) r (Fintype.card X) where
  graph := H.graph F
  touch := H.touch F
  proper := by
    rintro z w ⟨i,c,x,y,e,rfl,rfl⟩
    simp only [Function.comp_apply,H.put_col]
    exact (F c).proper _ _ e
  colored := by
    rintro z c d a ⟨i,x,p,e,rfl,rfl⟩
    simp only [Function.comp_apply,H.put_col]
    exact (F c).colored _ _ _ e
  body _ _ := base.graph false
  color _ _ := base.proper false
  value _ _ := r
  plain _ _ _ := rfl
  size _ _ := base.cap false
  large _ _ := large
  subtotal c := by simpa using span c
  part w c := H.pool (O.schedule w) c
  part_le _ _ := card_image_le.trans (card_le_univ _)
  coverZ := by
    rintro w ⟨k,x⟩
    by_cases h : ∃ c ∈ O.kept w, G.lift (O.schedule w) (ty x) c = k
    · obtain ⟨c,hc,rfl⟩ := h
      exact .inl ⟨c,hc,H.pool_mem _ _ _⟩
    exact .inr (O.coverX w k x h)
  upper w c := H.limit F (O.schedule w) c
end Chart

end
end Slots
