import Lax490680Proofs.SampleLow

namespace Lax490680Proofs

/-! Split each exterior list by assigning a different pair of coordinates
to every member, then use the first as the piece index. -/

open Finset MaximumTransversals.Shuffles
open scoped Classical
noncomputable section
namespace Slots

variable {X Y : Type} [Fintype X] [DecidableEq Y]

theorem cut (ty : X → Y) {m : ℕ} (hm : 0 < m)
    (wide : ∀ y, m ≤ (fibre ty y).card) :
    ∃ split : X → Fin m, ∀ (y : Y) (F : Finset (Fin m)),
      ((fibre ty y).filter fun x => split x ∈ F).card * m ≤
        (fibre ty y).card * (2 * F.card) := by
  let n (y : Y) := (fibre ty y).card
  let k (y : Y) := n y / m + 1
  have room (y : Y) : Nonempty (↥(fibre ty y) ↪ Fin m × Fin (k y)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    exact (Nat.lt_mul_div_succ _ hm).le
  let f y := Classical.choice (room y)
  let split (x : X) := (f (ty x) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).1
  have eq (y : Y) (x : X) (h : x ∈ fibre ty y) : (f y ⟨x,h⟩).1 = split x := by
    obtain rfl := (mem_filter.mp h).2
    rfl
  refine ⟨split,?_⟩
  intro y F
  let E := (fibre ty y).filter fun x => split x ∈ F
  let g : E → ↥(F ×ˢ (univ : Finset (Fin (k y)))) := fun x =>
    ⟨f y ⟨x.1,(mem_filter.mp x.2).1⟩,mem_product.mpr ⟨by
      rw [eq]; exact (mem_filter.mp x.2).2,mem_univ _⟩⟩
  have inj : Function.Injective g := fun x z h =>
    Subtype.ext (congrArg (fun a : ↥(fibre ty y) => a.val) ((f y).injective (congrArg Subtype.val h)))
  have count := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_coe,card_product,card_univ,Fintype.card_fin] at count
  apply (Nat.mul_le_mul_right m count).trans
  have bound : k y * m ≤ 2 * n y := by
    rw [show k y = n y / m + 1 from rfl,add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (wide y)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left F.card bound).trans
  unfold n
  exact le_of_eq (by ring)

theorem split_lists (ty : X → Y) {B v τ : ℕ} (big : 1 ≤ v) (high : τ ≤ 2^(v/10000))
    (wide : ∀ y, 2^((200*B+100)*v) ≤ (fibre ty y).card) :
    ∃ split : X → Fin (2^((200*B+100)*v)), ∀ (y : Y) (F : Finset (Fin (2^((200*B+100)*v)))),
      F.card ≤ 2*((3*τ)*(500*(3*τ))) →
        ((fibre ty y).filter fun x => split x ∈ F).card * 2^((200*B+4)*v) ≤
          (fibre ty y).card := by
  obtain ⟨split,law⟩ := cut ty (by positivity) wide
  refine ⟨split,fun y F h => ?_⟩
  have bound : 2*F.card ≤ 2^(96*v) := by
    calc
      _ ≤ 2*(2*((3*τ)*(500*(3*τ)))) := Nat.mul_le_mul_left _ h
      _ ≤ 2^15 * τ^2 := by nlinarith
      _ ≤ 2^15 * (2^(v/10000))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(96*v) by positivity)
  rw [mul_assoc, ← pow_add,show (200*B+4)*v+96*v = (200*B+100)*v by ring]
  exact (law y F).trans (Nat.mul_le_mul_left _ bound)

end Slots
end
