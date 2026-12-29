import Lax490680Proofs.SharpLimit
import Lax490680Proofs.SharpOutside

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested Numbers MaximumTransversals.Shuffles

variable {S C K Y L D A X R : Type} [Fintype S] [Fintype C] [Fintype Y] [Fintype L]
    [Fintype D] [Fintype A] [Fintype X] [Fintype K] [Fintype R]
    [DecidableEq Y] [Nonempty S] {G : Geo S C K Y}
    {B v τ e : ℕ}

omit [DecidableEq Y] in
theorem out_names (span : 2*radius B v + v + 10 ≤ τ)
    (q : Fintype.card Y ≤ 2^v) (units : Fintype.card C = 2^τ)
    (places : Fintype.card L = 2^(τ-radius B v))
    (endpoints : Fintype.card K = 2^(τ+2*radius B v)) :
    Fintype.card (Tile C Y K) ≤ 2^(3*τ) ∧ Fintype.card (Name C Y L K) ≤ 2^(3*τ) := by
  simp only [Tile,Name,Fintype.card_sum,Fintype.card_prod,units,places,endpoints]
  have low : 2^(τ-radius B v) ≤ (2:ℕ)^(τ+2*radius B v) := mono (by omega)
  have both := plus _ _ low (le_refl _)
  have prod := Nat.mul_le_mul q both
  rw [←pow_add] at prod
  have sm := plus _ _ (mono (show τ ≤ v + (τ+2*radius B v+1) by omega)) prod
  have h := sm.trans (mono (show v+(τ+2*radius B v+1)+1 ≤ 3*τ by omega))
  exact ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _) h,h⟩

theorem both (P : Packing G L (2^(3*radius B v))) (ty : X → Y) (k : ℕ)
    (big : 1000000000*(B+1) ≤ v) (many : 10000*v^2 ≤ τ) (upper : τ ≤ 2^(v/10000))
    (es : 69360 ≤ e) (q : Fintype.card Y ≤ 2^v) (a : Fintype.card A ≤ 2^(20*(B+1)*v))
    (wide : ∀ y, 2^((200*B+100)*v) ≤ (fibre ty y).card)
    (pay : 2^(3*radius B v) * Fintype.card X ≤ Fintype.card D)
    (sch : Fintype.card S ≤ 2^τ) (units : Fintype.card C = 2^τ)
    (places : Fintype.card L = 2^(τ-radius B v))
    (endpoints : Fintype.card K = 2^(τ+2*radius B v))
    (rows : Fintype.card R = outRows v τ)
    (few : ∀ z, 4*(univ.filter fun c => ¬G.allowed z c).card ≤ omissions B v τ) :
    ∃ V : C → Prop, (univ.filter V).card = outRows v τ ∧
      ∀ j : Bool, ∃ (W : Type) (which : C → Bool)
        (O : Outer G ty W D A V (fun c => kid B v τ k + (which c).toNat)
          (k+j.toNat) (allowance v) (Fintype.card D) (extraLoss v τ)),
        O.menu (2^((200*B+101)*v)) ∧ O.thin (2^((200*B+4)*v)) ∧
          Nonempty (Check C W O.active (toll τ) (((2^τ)^6)^e)) := by
  have l := limits big many (upper.trans (mono (by omega)))
  obtain ⟨tiles,names⟩ := out_names l.span q units places endpoints
  have bound : Fintype.card R ≤ 2^τ := rows.le.trans (mono (by omega))
  obtain ⟨b,count⟩ := roster C R (bound.trans_eq units.symm)
  obtain ⟨g,eq,total⟩ := Quota.select C (omissions B v τ) k (l.grant.trans_eq units.symm)
  let I := Fin (2^(meshBits B v))
  have card : Fintype.card I = 2^(meshBits B v) := Fintype.card_fin _
  obtain ⟨m⟩ := have_marking R (Name C Y L K) I (3*τ) (capacity B v τ)
    (by have := l.low; omega) (by unfold capacity; positivity) l.medium names (l.width.trans_eq card.symm)
    (by rw [rows,card]; exact l.seat)
  obtain ⟨sp,split⟩ := split_lists ty (by omega) upper wide
  obtain ⟨addr⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := I)
    (a.trans ((mono (by unfold meshBits; nlinarith)).trans_eq card.symm))
  refine ⟨b.sender,count.trans rows,?_⟩
  intro j
  let which (c : C) := decide (c ∈ (g j).group)
  have sum (F : Finset C) (ok : (g j).admissible F) :
      (∑ c ∈ F, (kid B v τ k + (which c).toNat)) = k+j.toNat := by
    simpa only [units,kid,which] using total j F ok
  have req : 2*(g j).h + Fintype.card Y * (Fintype.card L + 2*(g j).h) ≤ capacity B v τ := by
    rw [eq,places]
    exact (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ q)).trans l.bound
  obtain ⟨W,O,menu,thin,test⟩ := outside (J := 2^((200*B+4)*v)) P ty sp addr b (g j) m _ sum pay (by positivity)
    l.mark (by rw [eq]; exact l.small) (by rw [eq]; exact few) req split l.low es sch units
    bound tiles names (card.le.trans (mono l.fits))
  have cap : Fintype.card Y * Fintype.card I ≤ 2^((200*B+101)*v) := by
    rw [card]
    refine (Nat.mul_le_mul_right _ q).trans ?_
    rw [←pow_add]
    exact mono (by unfold meshBits; nlinarith)
  refine ⟨W,which,O,?_,thin,test⟩
  intro E z c
  obtain ⟨U,sz,cov⟩ := menu E z c
  exact ⟨U,sz.trans (mono cap),cov⟩

end Slots
end
