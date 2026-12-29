import Lax490680Proofs.CapStack
import Lax490680Proofs.CapLift

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

open Board
variable {C W D A Y : Type} {V : C → Prop} {s L t M price gap lim : ℕ}
    {col : A → Y} {bad : Finset A → Prop} [Fintype C] [Fintype D] [Fintype A]
namespace Inner
variable (R : Inner C W D A V s L t M price) (base : Stock A Y col s L bad)
    (large : Fintype.card A ≤ 3*(s-1)) (b : Bool)

def enter : Latent V D ⊕ Gate V D A → Up V D A Empty :=
  Sum.map id Sum.inl

theorem narrowReady (F : Frame A Y (Latent V D) (Output V D A Empty) col
    (shade V D col Empty.elim) s L t)
    {E : Finset (Latent V D ⊕ Gate V D A)} {J U}
    (good : F.Ready (E.image enter) J U) :
    ∃ I, (narrow F).Ready E I U ∧ ∀ z ∈ I, Sum.inl z ∈ J := by
  let I := univ.filter (fun z : Gate V D A => Sum.inl z ∈ J)
  have incl (z) (hz : z ∈ I) : Sum.inl z ∈ J := (mem_filter.mp hz).2
  have eq : I.image Sum.inl = J := by
    ext (z|e)
    · simp [I]
    exact nomatch e
  have size : I.card = J.card := by
    rw [←eq,card_image_of_injective _ Sum.inl_injective]
  refine ⟨I,⟨?_,by rw [size]; exact good.size,?_,?_,?_⟩,incl⟩
  · exact fun x hx y hy => good.safe _ (incl _ hx) _ (incl _ hy)
  · exact fun x hx he => good.clean _ (incl _ hx) (mem_image_of_mem enter he)
  · exact fun p hp he => good.exists_slot p hp (mem_image_of_mem enter he)
  · intro p hp
    obtain ⟨M,small,tch⟩ := good.width p hp
    exact ⟨M,small,fun z hz => tch _ (incl _ hz)⟩

def zone : Growth V D A → C
  | .inl ((i,_),_) => i.val
  | .inr (i,_) => i.val

theorem reserve {B : Type} (T : Machine (R.stack base large b) B)
    (E : Finset (Latent V D ⊕ Gate V D A)) (ok : ¬exposed V D M bad E) :
    (narrow (T.frame L)).reserves E M := by
  intro U small
  let fault (c : C) := ∃ d : D,
    if h : V c then ∃ l, bad (exLoss V E ⟨c,h⟩ d l)
    else Sum.inl (⟨c,h⟩,d) ∈ E
  let _ : DecidablePred fault := fun _ => Classical.propDecidable _
  let W₀ := univ.filter fault
  have amount : W₀.card ≤ M := Nat.le_of_not_gt ok
  have total : (W₀ ∪ U.image zone).card ≤ 3*M :=
    (card_union_le _ _).trans ((Nat.add_le_add amount (card_image_le.trans small)).trans (by omega))
  obtain ⟨w,fit,avoid⟩ := R.remove b _ total
  let S (c : C) : Finset D := if c ∈ (R.plan b).kept w then univ else ∅
  have inS {c d} (hd : d ∈ S c) : c ∈ (R.plan b).kept w := by
    by_contra h
    simp [S,h] at hd
  have intact {c d} (hd : d ∈ S c) : ¬fault c := fun hc =>
    avoid c (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hc⟩)) (inS hd)
  have noMark {c d} (hd : d ∈ S c) {u} (eq : zone u = c) : u ∉ U := fun hu =>
    avoid c (mem_union_right _ (mem_image.mpr ⟨u,hu,eq⟩)) (inS hd)
  have input : Input (R.stack base large b) L w ∅ S := by
    refine ⟨by simp [Safe],?_,(fun z => nomatch z),?_⟩
    · have eq (c) : ∑ d ∈ S c, (R.stack base large b).value c d =
          if c ∈ (R.plan b).kept w then ∑ d, (s-(R.branch b c d).toNat) else 0 := by
        by_cases h : c ∈ (R.plan b).kept w
        · unfold S; rw [if_pos h,if_pos h]; rfl
        · unfold S; rw [if_neg h,if_neg h,sum_empty]
      rw [card_empty,zero_add]
      simp only [eq]
      rw [← sum_filter (fun c => c ∈ (R.plan b).kept w)]
      have ix : univ.filter (fun c => c ∈ (R.plan b).kept w) = (R.plan b).kept w := by ext; simp
      rw [ix]
      exact (R.plan b).total w
    · intro c d hd
      obtain ⟨N,hN,mark⟩ := (R.plan b).sparse w fit c (inS hd) d
      exact ⟨N,hN,(fun z => nomatch z),mark⟩
  have direct (i : {c // ¬V c}) (d : D) (hd : d ∈ S i.val) :
      Sum.inl (i,d) ∉ E.image enter := by
    intro he
    apply intact hd
    refine ⟨d,?_⟩
    rw [dif_neg i.property]
    obtain ⟨p,hp,e⟩ := mem_image.mp he
    cases p with
    | inl p => exact Sum.inl.inj e ▸ hp
    | inr _ => contradiction
  have sender (i : {c // V c}) (d : D) (hd : d ∈ S i.val) (l : Label)
      (N : Finset A) (hn : N.card ≤ L) :
      ∃ J : Finset A, Safe ((R.stack base large b).body i.val d) J ∧
        J.card = (R.stack base large b).value i.val d ∧
        ∀ a ∈ J, a ∉ labelLoss V (E.image enter) i d l ∧ a ∉ N := by
    have alive : ¬bad (exLoss V E i d l) := by
      intro fail
      apply intact hd
      refine ⟨d,?_⟩
      rw [dif_pos i.property]
      exact ⟨l,fail⟩
    obtain ⟨J,safe,sz,clean⟩ :=
      base.sturdy (R.branch b i.val d) _ alive N (by omega)
    refine ⟨J,safe_of_ind safe,sz,fun a ha => ⟨?_,(clean _ ha).2⟩⟩
    intro e
    apply (clean _ ha).1
    rw [mem_exLoss]
    obtain ⟨p,hp,eq⟩ := mem_image.mp (mem_labelLoss.mp e)
    cases p with
    | inl _ => contradiction
    | inr p =>
      have : p = (i,d,a,l) := Sum.inl.inj (Sum.inr.inj eq)
      subst p; exact hp
  obtain ⟨J,hJ,hc⟩ := T.lift w ∅ S (E.image enter) input
    (by simp) direct sender
  obtain ⟨I,hI,sub⟩ := narrowReady _ hJ
  refine ⟨I,_,hI,?_,?_⟩
  · rintro ⟨i,d,a,l⟩ ha
    exact noMark (hc i d a l (sub _ ha)) rfl
  · rintro ⟨i,d⟩ hd a
    rw [Gather.pack_mem] at hd
    exact noMark hd rfl

end Inner

end
end Slots
