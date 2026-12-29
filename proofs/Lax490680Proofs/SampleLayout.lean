import Lax490680Proofs.SampleGeo
import Lax490680Proofs.InducedScale

namespace Lax490680Proofs

open Finset Nested.Induced
open scoped Classical
noncomputable section
namespace Slots

variable {S Y X Z : Type} {r : ℕ}

def makeGeo (F : Family S X Y r) (Z : Type) :
    Geo S (X × Z) (Exterior X Z r) Y where
  lift s i c := F.put s c i
  allowed s c := F.live s c.1
  inj s i := F.inj s i
  clash s t c d y ne h ok := F.permanent s t ne c ok y d h
  same s t u c d e i j nt nu a b := F.exterior s t u nt nu c i j d e a b

def makePacking (F : Family S X Y r) :
    Packing (makeGeo F (Fin (2^r))) X (2^(3*r)) where
  loc k := k.1.1
  cap := by
    intro x
    let f : Fin (2^r) × Word r → Exterior X (Fin (2^r)) r :=
      fun z => ((x,z.1),z.2)
    refine ⟨univ.image f,card_image_le.trans ?_,?_⟩
    · rw [card_univ,Fintype.card_prod,Fintype.card_fin,Plan.card_word]
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rintro ⟨⟨y,z⟩,w⟩ h
      change y = x at h
      subst y
      exact mem_image.mpr ⟨(z,w),mem_univ _,rfl⟩
  used s y x := (F.plan y).bin s x = 0
  image s y k := ((F.plan y).exterior_iff s k).symm

theorem geometry (Y : Type) [Fintype Y] (B v τ : ℕ)
    (colours : Fintype.card Y ≤ 2^(v/10))
    (big : 2^22*(B+1) ≤ v) (low : v^4 ≤ τ) (high : τ ≤ 2^v) :
    let r := 4000*(B+1)*v
    ∃ (C K L : Type) (_ : Fintype C) (_ : Fintype K) (_ : Fintype L)
      (G : Geo (Fin (2^(τ/v^4))) C K Y) (_ : Packing G L (2^(3*r))),
      Fintype.card C = 2^τ ∧ Fintype.card K = 2^(τ+2*r) ∧ Fintype.card L = 2^(τ-r) ∧
      ∀ s, 4*(univ.filter fun c => ¬G.allowed s c).card ≤ 2^(τ-r/2) := by
  let r := 4000*(B+1)*v
  have large : 8 ≤ v := by norm_num at big; omega
  have lo : v ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
  have hi : r ≤ τ := by
    have le : 4000*(B+1) ≤ v := by norm_num at big; omega
    exact (Nat.mul_le_mul_right v le).trans
      ((show v*v ≤ v^4 by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)).trans low)
  obtain ⟨X,fX,F,size⟩ := coloured big low high
    (colours.trans (Nat.pow_le_pow_right (by decide) (by change v/10 ≤ r; omega)))
  have units : Fintype.card (Units X r) = 2^τ := by
    rw [Fintype.card_prod,size,Fintype.card_fin,← pow_add,Nat.sub_add_cancel hi]
  refine ⟨_,_,_,inferInstance,inferInstance,fX,_,makePacking F,units,?_,size,?_⟩
  · change Fintype.card (Exterior X (Fin (2^r)) r) = 2^(τ+2*r)
    rw [Fintype.card_prod,units,Plan.card_word,pow_add,pow_mul 2 2 r]
    rfl
  · intro s
    exact F.budget s size (colours.trans (Nat.pow_le_pow_right (by decide)
      (by change v/10 ≤ r/4; omega))) (large.trans lo) hi

end Slots
end
