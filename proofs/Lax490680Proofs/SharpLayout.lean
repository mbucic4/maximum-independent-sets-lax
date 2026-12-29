import Lax490680Proofs.SharpBoth
import Lax490680Proofs.SharpReady
import Lax490680Proofs.SampleLayout

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers MaximumTransversals.Shuffles

variable {Y A U R P X : Type} [Fintype A] [Fintype Y] [Fintype U] [Fintype R]
    [Fintype P] [Fintype X] [DecidableEq Y]
    {col : A → Y} {s L B C D E e v₀ i v w y Z τ z k x : ℕ} {bad : Finset A → Prop}
    {base : Stock A Y col s L bad} {V : U → Prop} {γ : ℝ} {ty : X → Y}

local notation "A₁" => Growth V R A
local notation "S" => Fin (2^(τ/v^4))

structure Layout (B v τ k e : ℕ) {Y X : Type} [Fintype X] [DecidableEq Y] (ty : X → Y)
    (A P : Type) [Fintype A] [Fintype P]
    (T K : Type) [Fintype T] [Fintype K] (G : Geo (Fin (2^(τ/v^4))) T K Y) (F : T → Prop) :
    Prop where
  teams : Fintype.card T = 2^τ
  ranks : Fintype.card K = 2^(τ+2*radius B v)
  rows : (univ.filter F).card = outRows v τ
  grants : 2*omissions B v τ < Fintype.card T
  cost : Budget (Fintype.card P) (Fintype.card A) (Fintype.card X) (toll τ)
    (((2^τ)^6)^e) (Fintype.card P)
  plans : ∀ j : Bool, ∃ (W : Type) (which : T → Bool)
    (O : Outer G ty W P A F (fun c => kid B v τ k + (which c).toNat)
      (k+j.toNat) (allowance v) (Fintype.card P) (extraLoss v τ)),
      O.menu (2^((200*B+101)*v)) ∧ O.thin (2^((200*B+4)*v)) ∧
        Nonempty (Check T W O.active (toll τ) (((2^τ)^6)^e))

theorem Ready.layout (u : Settings B C D E e) (b : Ready base γ B C D E v₀ i v)
    (d : Lifted col s L B v bad V R)
    (pick : SharpChoice B C D E v y w τ) (lo : y-τ ≤ z) (eq : Equi ty x)
    (child : FrameSize γ w z (Fintype.card A₁) (Fintype.card Y)
      (kid B v τ k) (Fintype.card P) x) :
    ∃ (T K : Type) (_ : Fintype T) (_ : Fintype K) (G : Geo S T K Y) (F : T → Prop),
      Layout B v τ k e ty A₁ P T K G F := by
  have high := b.big.pos
  have colors := b.size.vertices.trans b.size.sites
  have big := b.big.big
  have grow := pick.step.grow
  have more := (Nat.mul_le_mul_right v u.growth.high).trans grow
  have block := Vol.grow b.size d.units d.copies d.count (show 320*(B+1)*v ≤ w by nlinarith)
  obtain ⟨floor,ceil⟩ := Vol.limits b.size d.units d.copies d.count
  have pay : 2^(3*radius B v) * Fintype.card X ≤ Fintype.card P := by
    rw [eq.card]
    exact charge child (by omega) more ceil
  have xsmall : Fintype.card X ≤ Fintype.card P :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans pay
  have cost := outside_budget u.scale u.growth b.big pick lo floor (child.cores block) xsmall
  have highT := pick.limit.trans (mono (show v/10000 ≤ v by omega))
  have gv : 2^22*(B+1) ≤ v := by norm_num; omega
  have wide (j : Y) : 2^((200*B+100)*v) ≤ (fibre ty j).card := by
    rw [eq.width]
    have height := child.height
    have := pick.step.forward
    have hw : 5*w ≤ z :=
      (show 5*w ≤ w^2 by nlinarith).trans
      ((Nat.pow_le_pow_right (by omega) (by decide)).trans height)
    exact (mono (by nlinarith [Nat.sub_add_cancel (show 4*w ≤ z by omega)])).trans child.wings
  obtain ⟨T,K,J,fT,fK,fJ,G,M,teams,ranks,places,few⟩ :=
    geometry Y B v τ colors gv pick.minsize highT
  have sch : Fintype.card S ≤ 2^τ := by
    rw [Fintype.card_fin]; exact mono (Nat.div_le_self _ _)
  let _ : Nonempty S := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; positivity)
  obtain ⟨F,rows,plans⟩ := both (R := Fin (outRows v τ)) M ty k big pick.many pick.limit u.large
    (colors.trans (mono (by omega))) ceil wide pay sch teams places ranks (Fintype.card_fin _) few
  have grants := (limits big pick.many highT).grant
  exact ⟨T,K,fT,fK,G,F,teams,ranks,rows,grants.trans_eq teams.symm,cost,plans⟩

end Slots
end
