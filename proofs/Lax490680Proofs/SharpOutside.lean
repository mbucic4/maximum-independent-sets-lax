import Lax490680Proofs.SharpMenu
import Lax490680Proofs.SlotWire
import Lax490680Proofs.SlotRise

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested Numbers MaximumTransversals.Shuffles

variable {S C K Y L D A X I R : Type} [Fintype S] [Fintype C] [Fintype Y] [Fintype L]
    [Fintype D] [Fintype A] [Fintype X] [Fintype K] [Fintype I] [DecidableEq I] [Fintype R]
    [DecidableEq Y] [Nonempty S] {d : ℕ} {G : Geo S C K Y} (P : Packing G L d) (ty : X → Y)
    (spl : X → I) (addr : A ↪ I) (b : Roster C R Unit) (g : Quota C)
    {t e k cost M h J target : ℕ} (m : Marking R (Name C Y L K) I k cost)

include P addr m in
theorem outside (s : C → ℕ) (tot : ∀ F, g.admissible F → (∑ c ∈ F, s c) = target)
    (pay : d*Fintype.card X ≤ Fintype.card D) (dp : 0 < d)
    (fits : 2*cost ≤ M) (small : 2*h ≤ g.h)
    (few : ∀ z, 4*(univ.filter fun c => ¬G.allowed z c).card ≤ g.h)
    (requests : 2*g.h + Fintype.card Y * (Fintype.card L + 2*g.h) ≤ k)
    (split : ∀ y, ∀ F : Finset I, F.card ≤ 2*cost →
        ((fibre ty y).filter fun x => spl x ∈ F).card * J ≤ (fibre ty y).card)
    (ts : 1 ≤ t) (es : 69360 ≤ e)
    (sch : Fintype.card S ≤ 2^t) (units : Fintype.card C = 2^t)
    (rows : Fintype.card R ≤ 2^t) (tiles : Fintype.card (Tile C Y K) ≤ 2^(3*t))
    (names : Fintype.card (Name C Y L K) ≤ 2^(3*t)) (mesh : Fintype.card I ≤ 2^t) :
    ∃ (W : Type) (O : Outer G ty W D A b.sender s target M (Fintype.card D) h),
      O.menu (Fintype.card Y * Fintype.card I) ∧ O.thin J ∧ Nonempty (Check C W O.active (toll t) (((2^t)^6)^e)) := by
  let p := P.directory
  let H := P.wire ty spl addr pay dp
  let W := Record (p.data b g m)
  let extra (w : W) := ∀ c ∈ w.kept, G.allowed w.schedule c
  let a := H.make p b g m s tot extra fits
  have rem (z : S) (E : Finset C) (hE : E.card ≤ h) :
      ∃ w, a.fit w ∧ w.schedule = z ∧ ∀ c ∈ E, c ∉ a.kept w := by
    let B := univ.filter fun c => ¬G.allowed z c
    have le : (E ∪ B).card ≤ g.h := by
      have : 4*B.card ≤ g.h := few z
      exact (card_union_le _ _).trans (by omega)
    obtain ⟨F,ok,avoid⟩ := g.pad _ le
    have size : (p.request z F).card ≤ k := by
      refine (P.ticket_bound z (univ \ F)).trans ?_
      rw [card_sdiff_of_subset (subset_univ _),card_univ,
        show Fintype.card C - F.card = 2*g.h by have := g.size ok; omega]
      exact requests
    obtain ⟨w,zw,kw,light⟩ := p.provide b g m z F ok (by omega) size
    refine ⟨w,⟨light,?_⟩,zw,?_⟩
    · unfold extra
      rw [zw,kw]
      exact fun c hc => Classical.byContradiction fun h => avoid c
        (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)) hc
    · change ∀ c ∈ E, c ∉ w.kept
      rw [kw]
      exact fun c hc => avoid c (mem_union_left _ hc)
  let O : Outer G ty W D A b.sender s target M (Fintype.card D) h := {
    toPlan := a
    schedule := Record.schedule
    allowed := fun _ h => h.2
    coverX := fun w k x unused => H.blocked p b g m w (.inr (k,x)) unused
    remove := rem
  }
  obtain ⟨w,_⟩ := rem (Classical.arbitrary _) ∅ (by simp)
  refine ⟨W,O,?_,?_,coverage p b g m ⟨w⟩ ts es sch units rows tiles names mesh⟩
  · intro E z c
    let choose (F : Finset (Y × I)) : Finset (D ⊕ X) := univ.filter fun j =>
      match j with
      | .inl r => Sum.inl (c,r) ∈ E
      | .inr x => Sum.inr (G.lift z (ty x) c,x) ∈ E ∨ (ty x,spl x) ∈ F
    refine ⟨univ.image choose,card_image_le.trans ?_,?_⟩
    · rw [card_univ,Fintype.card_finset,Fintype.card_prod]
    intro u _ eq _
    let F : Finset (Y × I) := univ.filter fun r =>
      ∃ i, O.active u i ∧ p.mask b m i (.inr (r.1,G.lift z r.1 c)) r.2
    refine mem_image.mpr ⟨F,mem_univ _,?_⟩
    ext j
    cases j with
    | inl r => simp [choose]
    | inr x =>
      simp only [choose,mem_filter,mem_univ,true_and,F,mem_presented_wing,eq]
      rfl
  intro u fit c hc y
  let z := G.lift u.schedule y c
  obtain ⟨F,sz,cov⟩ := fit.1 (.inr (y,z)) ⟨c,hc,rfl⟩
  have hs : ((fibre ty y).filter fun x => ∃ i, O.active u i ∧
        O.marks i (.inr (G.lift (O.schedule u) (ty x) c,x))) ⊆
        ((fibre ty y).filter fun x => spl x ∈ F) := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    obtain ⟨mem,i,act,hit⟩ := hx
    have eq : ty x = y := (mem_filter.mp mem).2
    refine ⟨mem,cov i act _ ?_⟩
    unfold z
    rw [←eq]
    exact hit
  have res := le_trans (Nat.mul_le_mul_right J (card_le_card hs)) (split y F sz)
  convert res using 1 <;> try rfl
  apply congrArg (fun n : ℕ => n * J)
  apply congrArg Finset.card
  ext
  simp only [mem_filter]

end Slots
end
