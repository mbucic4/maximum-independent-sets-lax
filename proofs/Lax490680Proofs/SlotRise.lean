import Lax490680Proofs.SlotInner

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested Numbers

variable {C D A R : Type} [Fintype C] [Fintype D] [Fintype A] [Fintype R]
variable {s L v e B : ℕ}

theorem roster (C R : Type) [Fintype C] [Fintype R] (le : Fintype.card R ≤ Fintype.card C) :
    ∃ b : Roster C R Unit, (univ.filter b.sender).card = Fintype.card R := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (α := R × Unit) (β := C) (by simpa using le)
  exact ⟨⟨i⟩,by rw [Roster.count]; simp⟩

theorem inside (large : 20 ≤ v) (es : 69360 ≤ e)
    (sp : 0 < s) (lp : 10000000*v^2 ≤ L)
    (wide : 32 ≤ Fintype.card A) (small : Fintype.card A ≤ 2^v)
    (units : Fintype.card C = 2^(16*v)) (cores : Fintype.card D = (2^(16*v))^B)
    (rows : Fintype.card R = 2^(15*v)) :
    ∃ (W : Type) (V : C → Prop)
      (P : Inner C W D A V s L (raisedValue B v s) (allowance v) (Fintype.card D)),
      (univ.filter V).card = 2^(15*v) ∧
      ∀ j, Nonempty (Check C W (P.plan j).active (toll (16*v)) (((2^(16*v))^6)^e)) := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by rw [cores]; positivity)
  let H := 2^(8*v)
  have hp : 0 < H := by unfold H; positivity
  have two : 2*H = 2^(8*v+1) := by unfold H; rw [pow_succ,Nat.mul_comm 2]
  have grant : 2*H < Fintype.card C := by rw [units,two]; exact strict (by omega)
  have many : H+1 ≤ Fintype.card R := by
    refine le_trans (show H+1 ≤ 2*H by omega) ?_
    rw [rows,two]
    exact mono (by omega)
  have few : Fintype.card R ≤ Fintype.card C := by rw [rows,units]; exact mono (by omega)
  obtain ⟨b,count⟩ := roster C R few
  obtain ⟨I,inside,size⟩ := exists_subset_card_eq (many.trans_eq count.symm)
  let g : Quota C := ⟨I,H,by omega,by omega⟩
  have high : g.high = 1 := by simp [Quota.high,g,size]
  have first : ∀ c ∈ g.group, b.sender c := fun _ h => (mem_filter.mp (inside h)).2
  obtain ⟨m⟩ := have_marking R C A (16*v) (2*H) (by omega) (by omega)
    (by omega) units.le wide (by rw [rows]; exact rise_room large small)
  let p := dirIn C
  let M := mapIn C D A
  have room : 2*(16*v*(500*(16*v))) ≤ L := by nlinarith
  let W := Record (p.data b g m)
  have rem (E : Finset C) (h : E.card ≤ 3*allowance v) :
      ∃ w : W, p.light b g m w ∧ ∀ c ∈ E, c ∉ w.kept := by
    have le : 3*allowance v ≤ H := by
      have ha : H = 2^(8*v-3)*2^3 := by unfold H; rw [←pow_add,Nat.sub_add_cancel (by omega)]
      unfold allowance
      omega
    obtain ⟨J,gJ,avoid⟩ := g.pad E (h.trans le)
    have ok : (p.request () J).card ≤ 2*H := by
      change (univ \ J).card ≤ 2*g.h
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      have := g.size gJ
      omega
    obtain ⟨w,_,eq,light⟩ := p.provide b g m () J gJ le_rfl ok
    exact ⟨w,light,eq.symm ▸ avoid⟩
  let P : Inner C W D A b.sender s L (raisedValue B v s) (allowance v) (Fintype.card D) := {
    branch := g.branch
    plain := fun j c h d => g.regular _ first j c d h
    plan := fun j => M.make p b g m _ (by
      intro J a
      rw [g.raised high s sp j J a,units,cores]
      rfl) (fun _ => True) room
    remove := by
      intro j E h
      obtain ⟨w,light,avoid⟩ := rem E h
      exact ⟨w,⟨light,trivial⟩,avoid⟩
  }
  obtain ⟨w,_⟩ := rem ∅ (by simp)
  have bound : Fintype.card C ≤ 2^(3*(16*v)) := units.le.trans (mono (by omega))
  exact ⟨W,b.sender,P,count.trans rows,fun _ => coverage p b g m ⟨w⟩ (by omega) es
    (by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide)) units (few.trans_eq units) bound bound (small.trans (mono (by omega)))⟩

end Slots
end
