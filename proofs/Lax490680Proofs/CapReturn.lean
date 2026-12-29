import Lax490680Proofs.CapPicks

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

omit [Fintype C] [Fintype K] in
theorem gather [DecidableEq (D ⊕ X)] (π : S → C → group (tag (P := D) ty))
    (hf : ∀ j c d, (π j c).val (.inl d) = .inl (H.core j c d))
    (hg : ∀ j c x, (π j c).val (.inr x) = .inr (H.wing j c x))
    (fit : O.fit w)
    (ok : ∀ c ∈ O.kept w, (F c).success
      (discard (tag ty) (presented O E w c) (π (O.schedule w) c))) :
    ∃ I U, Picks H F O E w I U := by
  let loss (c) := discard (tag ty) (presented O E w c) (π (O.schedule w) c)
  have aux (c) : ∃ I U, (c ∈ O.kept w ∧ (F c).Ready (loss c) I U) ∨
      (c ∉ O.kept w ∧ I = ∅ ∧ U = ∅) := by
    by_cases hc : c ∈ O.kept w
    · obtain ⟨I,U,k⟩ := ok c hc
      exact ⟨I,U,.inl ⟨hc,k⟩⟩
    exact ⟨∅,∅,.inr ⟨hc,rfl,rfl⟩⟩
  choose I U state using aux
  have goodX (c x) (hx : x ∈ I c) :
      c ∈ O.kept w ∧ (F c).Ready (loss c) (I c) (U c) := by
    refine (state c).resolve_right (fun k => ?_)
    rw [k.2.1] at hx
    contradiction
  have goodD (c d) (hd : d ∈ U c) :
      c ∈ O.kept w ∧ (F c).Ready (loss c) (I c) (U c) := by
    refine (state c).resolve_right (fun k => ?_)
    rw [k.2.2] at hd
    contradiction
  refine ⟨I,U,fit,?_,?_,fun c x hx => (goodX c x hx).1,
    fun c d hd => (goodD c d hd).1,?_,?_,fun c d hd => (goodD c d hd).2.width _ hd⟩
  · intro c
    rcases state c with k|k
    · exact k.2.safe
    · simp [k.2.1,Safe]
  · intro c
    rcases state c with k|k
    · rw [if_pos k.1]
      exact k.2.size
    · simp [k.1,k.2.1,k.2.2]
  · intro c x hx
    have ban : (π (O.schedule w) c).val (.inr x) ∉ presented O E w c :=
      fun h => (goodX c x hx).2.clean _ hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [hg,mem_presented_wing,H.color] at ban
    exact ⟨fun h => ban (.inl h),fun i act hit => ban (.inr ⟨i,act,hit⟩)⟩
  · intro c d hd
    have ban : (π (O.schedule w) c).val (.inl d) ∉ presented O E w c :=
      fun h => (goodD c d hd).2.exists_slot _ hd (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [hf,mem_presented_core] at ban
    exact ban

theorem finish {B : Type} (base : Stock A Y col r L bad) (large : Fintype.card A ≤ 3*r)
    (span : ∀ c, Fintype.card D*r ≤ s c)
    (T : Machine (H.assemble F O base large span) B)
    (E₀ : Finset (Up V D A (K × X)))
    (f : Picks H F O (promotedLoss V bad E₀) w I U) : (T.frame (2*L)).success E₀ := by
  let R := H.chosen (O.schedule w) U
  have good (c d) (hd : d ∈ R c) : Sum.inl (c,d) ∉ promotedLoss V bad E₀ := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact f.slot c p hp
  have direct (i : {c // ¬V c}) (d : D) (hd : d ∈ R i.val) : Sum.inl (i,d) ∉ E₀ :=
    fun h => good _ _ hd ((mem_promoted_plain _ _).mpr h)
  have sender (i : {c // V c}) (d : D) (hd : d ∈ R i.val) (l : Label)
      (N : Finset A) (hn : N.card ≤ 2*L) :
      ∃ J : Finset A, Safe ((H.assemble F O base large span).body i.val d) J ∧
        J.card = (H.assemble F O base large span).value i.val d ∧
        ∀ a ∈ J, a ∉ labelLoss V E₀ i d l ∧ a ∉ N := by
    have alive : ¬bad (labelLoss V E₀ i d l) :=
      fun h => good _ _ hd ((mem_promoted_sender _ _).mpr ⟨l,h⟩)
    obtain ⟨J,k,sz,clean⟩ := base.sturdy false _ alive _ hn
    exact ⟨J,safe_of_ind k,sz,clean⟩
  have ext (z : K × X) (hz : z ∈ H.collection (O.schedule w) I) :
      Sum.inr (Sum.inr z) ∉ E₀ := by
    obtain ⟨c,x,hx,rfl⟩ := fromCollection hz
    exact fun h => (f.exterior _ _ hx).1 (mem_promoted_wing.mpr h)
  obtain ⟨J,ok,_⟩ := T.lift w _ R E₀ (f.input base large span) ext direct sender
  exact ⟨J,_,ok⟩

end Chart

theorem Outer.build [Nonempty A] [DecidableEq (D ⊕ X)]
    (O : Outer G ty W D A V s t L price h)
    (base : Stock A Y col r L bad)
    (F : ∀ c, Frame A Y D X col ty r L (s c))
    (budget : Budget (Fintype.card D) (Fintype.card A) (Fintype.card X) gap lim price)
    (test : Check C W O.active gap lim) (bal : Balanced col)
    (large : Fintype.card A ≤ 3*r) (span : ∀ c, Fintype.card D*r ≤ s c)
    (π : S → C → group (tag (P := D) ty)) :
    ∃ U : Frame A Y (Latent V D) (Output V D A (K × X)) col
        (shade V D col (ty ∘ Prod.snd)) r (2*L) t,
    ∀ E w, O.fit w → (∀ c ∈ O.kept w, (F c).success (discard (tag ty)
      (presented O (promotedLoss V bad E) w c) (π (O.schedule w) c))) → U.success E := by
  obtain ⟨f,g,hf,hg,eq⟩ := split_shuffle π
  let H : Chart G ty D := ⟨f,g,eq⟩
  obtain ⟨T⟩ := installMachine (H.assemble F O base large span) test budget bal
  refine ⟨T.frame (2*L),?_⟩
  intro E w fit ok
  obtain ⟨I,U,k⟩ := Chart.gather (H := H) (F := F) π hf hg fit ok
  exact Chart.finish base large span T E k

end
end Slots
