/-
Certify two exact quotas with distinct labels for the retained units.
This avoids any binary counting circuit. The labels also make overlaps
between the different field predicates harmless.
-/
import Lax490680Proofs.TestRecord

namespace Lax490680Proofs

open Finset
namespace ShortClauses.RecordData
variable {S C H J U : Type} [DecidableEq C] (P : RecordData S C H J U)

abbrev Seat := Fin P.high ⊕ Fin P.low

def upperSeat : P.Seat → Prop
  | .inl _ => True
  | .inr _ => False

def fits (f : P.Seat → C) : Prop :=
  Function.Injective f ∧ ∀ i, f i ∈ P.group ↔ P.upperSeat i

/-- A quota choice is precisely the image of a correctly grouped injection. -/
theorem seats (K : Finset C) :
    ((P.group ∩ K).card = P.high ∧ (K \ P.group).card = P.low) ↔
      ∃ f : P.Seat → C, P.fits f ∧ ∀ c, c ∈ K ↔ ∃ i, f i = c := by
  constructor
  · intro h
    let a : Fin P.high ≃ ↥(P.group ∩ K) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h.1)).symm
    let b : Fin P.low ≃ ↥(K \ P.group) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h.2)).symm
    let f : P.Seat → C := Sum.elim (fun i => (a i).val) (fun j => (b j).val)
    have tag : ∀ i, f i ∈ P.group ↔ P.upperSeat i := by
      rintro (i | j)
      · exact iff_true_intro (mem_inter.mp (a i).property).1
      · exact iff_false_intro (mem_sdiff.mp (b j).property).2
    refine ⟨f, ⟨?_, tag⟩, ?_⟩
    · rintro (i|j) (i'|j') h'
      · exact congrArg Sum.inl (a.injective (Subtype.ext h'))
      · have p := (tag (.inl i)).mpr trivial
        rw [h'] at p
        exact False.elim ((tag _).mp p)
      · have p := (tag (.inl i')).mpr trivial
        rw [← h'] at p
        exact False.elim ((tag _).mp p)
      · exact congrArg Sum.inr (b.injective (Subtype.ext h'))
    · intro c
      constructor
      · intro hc
        by_cases hg : c ∈ P.group
        · let z : ↥(P.group ∩ K) := ⟨c,mem_inter.mpr ⟨hg,hc⟩⟩
          exact ⟨Sum.inl (a.symm z), congrArg Subtype.val (a.apply_symm_apply z)⟩
        · let z : ↥(K \ P.group) := ⟨c,mem_sdiff.mpr ⟨hc,hg⟩⟩
          exact ⟨Sum.inr (b.symm z), congrArg Subtype.val (b.apply_symm_apply z)⟩
      · rintro ⟨i|j,rfl⟩
        · exact (mem_inter.mp (a i).property).2
        · exact (mem_sdiff.mp (b j).property).1
  · rintro ⟨f,⟨inj,tag⟩,image⟩
    have high : P.group ∩ K = univ.image (fun i => f (.inl i)) := by
      ext c
      constructor
      · intro h
        obtain ⟨hg, hk⟩ := mem_inter.mp h
        obtain ⟨i|j,rfl⟩ := (image c).mp hk
        · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
        · exact False.elim ((tag _).mp hg)
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨(tag _).mpr trivial, (image _).mpr ⟨_,rfl⟩⟩
    have low : K \ P.group = univ.image (fun i => f (.inr i)) := by
      ext c
      constructor
      · intro h
        obtain ⟨hk, hg⟩ := mem_sdiff.mp h
        obtain ⟨i|j,rfl⟩ := (image c).mp hk
        · exact (hg ((tag _).mpr trivial)).elim
        · exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact mem_sdiff.mpr ⟨(image _).mpr ⟨_,rfl⟩, (tag _).mp⟩
    have ai : Function.Injective (fun i => f (.inl i)) := inj.comp Sum.inl_injective
    have bi : Function.Injective (fun i => f (.inr i)) := inj.comp Sum.inr_injective
    rw [high, low, card_image_of_injective _ ai, card_image_of_injective _ bi]
    simp

theorem seats_le [Fintype C] (hne : Nonempty (Record P)) :
    Fintype.card P.Seat ≤ Fintype.card C := by
  obtain ⟨w⟩ := hne
  obtain ⟨f, hf, _⟩ := (P.seats w.kept).mp ⟨w.upper, w.lower⟩
  exact Fintype.card_le_of_injective f hf.1

end ShortClauses.RecordData
