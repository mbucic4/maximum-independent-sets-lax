import Lax490680Proofs.SlotNames
import Lax490680Proofs.SampleSplit
import Lax490680Proofs.SamplePresent

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots.Packing

variable {S C K Y L D A X I : Type} [Fintype C] [Fintype Y] [Fintype L]
    [Fintype D] [Fintype A] [Fintype X] [Fintype K] {d : ℕ}
    {G : Geo S C K Y} (P : Packing G L d) (ty : X → Y) (spl : X → I) (addr : A ↪ I)
    (pay : d*Fintype.card X ≤ Fintype.card D)

def wire (pay : d*Fintype.card X ≤ Fintype.card D) (dp : 0 < d) :
    Mapper P.directory D A (K × X) I (Fintype.card D) where
  tile z := z.elim (fun p => .inl p.1) (fun p => .inr (ty p.2,p.1))
  piece z := z.elim (fun p => addr p.2.2) (fun p => spl p.2)
  root := Sum.inl
  addr := addr
  core _ _ _ := rfl
  place _ _ _ := rfl
  fixed _ _ _ := Iff.rfl
  size := by
    rintro (c|⟨y,l|k⟩) i
    · let E := (univ : Finset D) ×ˢ (univ.filter fun a : A => addr a = i)
      have uniq : (univ.filter fun a : A => addr a = i).card ≤ 1 := by
        apply card_le_one.mpr
        exact fun _ ha _ hb => addr.injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      refine ⟨E.image (fun z : D × A => Sum.inl (c,z)),card_image_le.trans ?_,?_⟩
      · unfold E
        rw [card_product,card_univ]
        simpa using Nat.mul_le_mul_left (Fintype.card D) uniq
      · rintro (⟨u,j,a⟩|⟨k,x⟩) h eq
        · simp [directory,labels] at h
          subst u
          exact mem_image.mpr ⟨(j,a),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,eq⟩⟩,rfl⟩
        · simp [directory,labels] at h
    · obtain ⟨F,small,cover⟩ := P.cap l
      refine ⟨(F ×ˢ (univ : Finset X)).image Sum.inr,card_image_le.trans ?_,?_⟩
      · rw [card_product,card_univ]
        exact (Nat.mul_le_mul_right _ small).trans pay
      · rintro (⟨u,j,a⟩|⟨k,x⟩) h eq
        · simp [directory,labels] at h
        · simp [directory,labels] at h
          exact mem_image.mpr ⟨(k,x),mem_product.mpr ⟨cover _ h.2.symm,mem_univ _⟩,rfl⟩
    · refine ⟨univ.image (fun x : X => Sum.inr (k,x)),card_image_le.trans ?_,?_⟩
      · rw [card_univ]
        exact (Nat.le_mul_of_pos_left _ dp).trans pay
      · rintro (⟨u,j,a⟩|⟨i,x⟩) h eq
        · simp [directory,labels] at h
        · simp [directory,labels] at h
          exact mem_image.mpr ⟨x,mem_univ _,by rw [h.2]⟩

end Slots.Packing
end
