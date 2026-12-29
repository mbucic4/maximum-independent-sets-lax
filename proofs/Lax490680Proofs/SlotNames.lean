import Lax490680Proofs.SlotMapper

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots

abbrev Tile (C Y K : Type) := C ⊕ Y × K
abbrev Name (C Y L K : Type) := C ⊕ Y × (L ⊕ K)

variable {C S Y K L : Type} [Fintype C] [Fintype Y] [Fintype L]
    {d : ℕ} {G : Geo S C K Y} (P : Packing G L d)

namespace Packing

def labels : Tile C Y K → Finset (Name C Y L K)
  | .inl c => {.inl c}
  | .inr (y,k) => {.inr (y,.inl (P.loc k)), .inr (y,.inr k)}

def tickets (s : S) (D : Finset C) : Finset (Name C Y L K) :=
  D.image Sum.inl ∪ univ.biUnion fun i =>
    ((univ.filter fun y => ¬P.used s i y).image fun y => Sum.inr (i,Sum.inl y)) ∪
    (D.image fun c => Sum.inr (i,Sum.inr (G.lift s i c)))

omit [Fintype C] in
theorem ticket_bound (s : S) (D : Finset C) :
    (P.tickets s D).card ≤ D.card + Fintype.card Y * (Fintype.card L + D.card) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add card_image_le
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Y, (Fintype.card L + D.card) := sum_le_sum fun _ _ =>
      (card_union_le _ _).trans (Nat.add_le_add
        (card_image_le.trans (card_le_univ _)) card_image_le)
    _ = _ := by simp

def directory : Directory S C (Tile C Y K) (Name C Y L K) where
  holder s c t := t.elim (fun d => c = d) (fun a => G.lift s a.1 c = a.2)
  tags := P.labels
  request s J := P.tickets s (univ \ J)
  sparse := by rintro (c|⟨y,k⟩) <;> simp [labels]
  covers := by
    rintro s J (c|⟨y,k⟩)
    · simp [labels,tickets]
    have eq : (¬P.used s y (P.loc k) ∨ ∃ c ∉ J, G.lift s y c = k) ↔
        ¬∃ c ∈ J, G.lift s y c = k := by
      rw [P.image]
      constructor
      · rintro (none|⟨c,hc,e⟩) ⟨i,hi,f⟩
        · exact none ⟨_,f⟩
        · exact hc ((G.inj s y (f.trans e.symm)) ▸ hi)
      · intro no
        by_cases h : ∃ c, G.lift s y c = k
        · obtain ⟨c,f⟩ := h
          exact .inr ⟨c,fun a => no ⟨c,a,f⟩,f⟩
        exact .inl h
    simpa [labels,tickets] using eq

end Packing
end Slots
end
