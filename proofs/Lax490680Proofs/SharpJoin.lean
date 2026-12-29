import Lax490680Proofs.SharpLayout
import Lax490680Proofs.SharpStep
import Lax490680Proofs.CapReturn

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers MaximumTransversals.Shuffles

theorem Frame.subtotal {A P Y X : Type} [Fintype A] [Fintype P]
    {col : A → Y} {ty : X → Y} {s L k : ℕ} (F : Frame A Y P X col ty s L k)
    (bound : s ≤ Fintype.card A) : Fintype.card P*s ≤ k := by
  obtain ⟨J,_,size⟩ := exists_subset_card_eq (bound.trans_eq (card_univ (α := A)).symm)
  have bySlot : ∑ a : A, (if a ∈ J then 1 else (0:ℕ)) = s := by simp [size]
  have ok := F.upper ∅ (by simp [Safe]) (fun _ a => if a ∈ J then 1 else 0)
    (by intro _ _; split <;> decide) (fun _ => bySlot.le) (by simp)
  simpa only [card_empty,zero_add,bySlot,sum_const,smul_eq_mul,card_univ] using ok

variable {Y A U R P X T K : Type} [Fintype A] [Fintype Y] [Fintype U] [Fintype R]
    [Fintype P] [Fintype X] [DecidableEq Y] [Fintype T] [Fintype K]
    {col : A → Y} {s L B C D E e v₀ i v w y Z τ z k x Z' : ℕ} {bad : Finset A → Prop}
    {base : Stock A Y col s L bad} {V : U → Prop} {γ : ℝ} {ty : X → Y}
    {G : Geo (Fin (2^(τ/v^4))) T K Y} {F : T → Prop}

local notation "A₁" => Growth V R A
local notation "S" => Fin (2^(τ/v^4))

local notation "B₁" => raisedValue B v s
local notation "L₁" => allowance v
local notation "c₁" => Vol.growthTag V R col
local notation "kk" => kid B v τ k

set_option maxHeartbeats 800000 in
theorem Ready.join (u : Settings B C D E e) (b : Ready base γ B C D E v₀ i v)
    (d : Lifted col s L B v bad V R)
    (new : Stock A₁ Y c₁ B₁ L₁ (faulty V R L₁ bad))
    (goal : Goal v y k)
    (pick : SharpChoice B C D E v y w τ) (lo : y-τ ≤ z)
    (jump : loss D E w z+2000*v^2 ≤ loss D E v y+τ/v^4)
    (eq : Equi ty x)
    (child : FrameSize γ w z (Fintype.card A₁) (Fintype.card Y) kk (Fintype.card P) x)
    (prior : ∀ j : Bool, ∃ H : Frame A₁ Y P X c₁ ty B₁ L₁ (kk+j.toNat),
      H.Low B v₀ (i+1) w z (loss D E w z))
    (l : Layout B v τ k e ty A₁ P T K G F) :
    Result col s L B v₀ i v y (loss D E v y) k γ := by
  have high := b.big.pos
  have colors := b.size.vertices.trans b.size.sites
  have big := b.big.big
  have more := (Nat.mul_le_mul_right v u.growth.high).trans pick.step.grow
  have block := Vol.grow b.size d.units d.copies d.count (show 320*(B+1)*v ≤ w by nlinarith)
  have size : 2*B₁ ≤ Fintype.card A₁ := block.cap
  have fit : Fintype.card A₁ ≤ 3*B₁ := by
    have h : 2*Fintype.card A₁ ≤ 5*(B₁-1) := block.large
    omega
  let _ : Nonempty A₁ := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by positivity) (Vol.limits b.size d.units d.copies d.count).1)
  have hi : τ ≤ y/10 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have := Nat.mul_le_mul_right τ u.growth.pos
    nlinarith only [this,pick.few]
  have low := pick.many
  obtain ⟨a,uniform⟩ := b.equi
  obtain ⟨_,equal⟩ := Vol.growth_color uniform V R
  obtain ⟨x₀,typed,counts⟩ := Vol.fall b.size d.units d.count uniform eq child
    goal.height goal.low goal.high (r := radius B v)
    (by unfold radius; nlinarith) (by nlinarith) (by unfold radius; nlinarith)
    l.teams l.ranks l.rows rfl l.grants (by rw [l.teams]; rfl)
  refine ⟨_,_,_,_,_,x₀,typed,counts,?_⟩
  intro j
  obtain ⟨W,which,O,menu,thin,⟨test⟩⟩ := l.plans j
  choose H lowH using prior
  have span (c : T) : Fintype.card P * B₁ ≤ kk+(which c).toNat :=
    (H (which c)).subtotal (by omega)
  obtain ⟨U₀,res⟩ := d.inside false
  have gv : 2^22*(B+1) ≤ v := by norm_num; omega
  have current := loss_bounds (D := D) (E := E) b.size.scale goal.height
  have next := loss_bounds (D := D) (E := E) block.scale child.height
  exact Outer.simultaneous (τ := τ) O (fun c => H (which c)) U₀ b.law
    (by omega) u.growth.pos (by omega) d.units d.shape
    pick.step.forward pick.step.ub pick.step.small b.init b.index
    goal.height lo (by omega) hi current.1 jump l.teams (Fintype.card_fin _) l.ranks
    gv colors (eq.listSize block child) thin next.2.1 more menu (fun c => lowH (which c)) res
    (fun π => O.build new (fun c => H (which c)) l.cost test (equal.balanced b.size.colors)
      fit span π)

end Slots
end
