import Lax490680Proofs.ProbSpoil
import Lax490680Proofs.SamplePresent

namespace Lax490680Proofs

/-!
## Physical position lists

A slot contains an entire permanent list, or a single exterior class
in one bin. Its holder is needed only for a used slot. Unused slots
may cause extra prescribed omissions, still at most one per spoil.
-/

open Finset
open scoped Classical
noncomputable section
namespace Slots.Together

open MaximumTransversals.Prob MaximumTransversals.Shuffles

variable {S C K Y P X A Q W Ω : Type} {G : Geo S C K Y} {ty : X → Y}

abbrev Slot (C K Y : Type) := C ⊕ K × Y
abbrev Object (C K P X : Type) := (C × P) ⊕ K × X

def list {C K P : Type} (ty : X → Y) : Object C K P X → Slot C K Y
  | .inl (c,_) => .inl c
  | .inr (k,x) => .inr (k,ty x)

def dest (G : Geo S C K Y) (s : S) (c : C) : Option Y → Slot C K Y
  | none => .inl c
  | some y => .inr (G.lift s y c,y)

def putG (G : Geo S C K Y) (ty : X → Y) (s : S) (c : C) :
    P ⊕ X → Object C K P X
  | .inl p => .inl (c,p)
  | .inr x => .inr (G.lift s (ty x) c,x)

lemma at_list (s : S) (c : C) (i : P ⊕ X) :
    list ty (putG G ty s c i) = dest G s c (tag ty i) := by cases i <;> rfl

def slotKind : Slot C K Y → Option Y
  | .inl _ => none
  | .inr (_,y) => some y

def holder [Nonempty C] (G : Geo S C K Y) (s : S) : Slot C K Y → C
  | .inl c => c
  | .inr (k,y) => Function.invFun (G.lift s y) k

lemma holder_dest [Nonempty C] (G : Geo S C K Y) (s : S) (c : C) (j : Option Y) :
    holder G s (dest G s c j) = c := by
  cases j with
  | none => rfl
  | some y => exact Function.leftInverse_invFun (G.inj s y) c

lemma kind_dest (G : Geo S C K Y) (s : S) (c : C) (j : Option Y) :
    slotKind (dest G s c j) = j := by cases j <;> rfl

def forget : Object C K P X → P ⊕ X
  | .inl (_,p) => .inl p
  | .inr (_,x) => .inr x

theorem put_inj (ty : X → Y) (s : S) (c : C) :
    Function.Injective (putG G (P := P) ty s c) := by
  have inv : Function.LeftInverse forget (putG G (P := P) ty s c) := by
    intro i
    cases i <;> rfl
  exact inv.injective

section Size
variable [Fintype C] [Fintype K] [Fintype P] [Fintype X]
    [DecidableEq C] [DecidableEq K] [DecidableEq Y]

/-- Every physical slot has exactly the length of the matching local list. -/
theorem slot_length (ty : X → Y) (n : Slot C K Y) :
    (fibre (list (P := P) ty) n).card =
      (fibre (tag (P := P) ty) (slotKind n)).card := by
  apply card_bij (fun u _ => forget u)
  · intro u hu
    have h := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [← h]; cases u <;> rfl⟩
  · intro u hu v hv he
    have same := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    rcases u with ⟨c,p⟩|⟨c,x⟩ <;> rcases v with ⟨d,r⟩|⟨d,y⟩ <;>
      simp [forget, list] at he same ⊢
    · exact ⟨same, he⟩
    · exact ⟨same.1, he⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    rcases i with p|x <;> rcases n with c|⟨c,y⟩ <;> simp [tag, slotKind] at h
    · exact ⟨.inl (c,p), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    · exact ⟨.inr (c,x), mem_filter.mpr ⟨mem_univ _, by simp [list,h]⟩, rfl⟩

end Size

variable {V : C → Prop} {s : C → ℕ} {t L price H : ℕ}

def marks (Z : Outer G ty W P A V s t L price H) (w : W) (c : C) : P ⊕ X → Prop
  | .inl _ => False
  | .inr x => ∃ i, Z.active w i ∧ Z.marks i (.inr (G.lift (Z.schedule w) (ty x) c,x))

variable [Fintype P] [Fintype X]

lemma mem_presented {Z : Outer G ty W P A V s t L price H}
    {E : Finset (Object C K P X)} {w : W} {c : C} {i : P ⊕ X} :
    i ∈ presented Z E w c ↔ putG G ty (Z.schedule w) c i ∈ E ∨ marks Z w c i := by
  cases i <;> simp [putG,marks]

def extra (J' : ℕ) : Option Y → ℝ
  | none => 0
  | some _ => 1/J'

variable [DecidableEq Y]

theorem thin_marks (Z : Outer G ty W P A V s t L price H)
    {J' : ℕ} (hj' : 0 < J') (thin : Z.thin J')
    (w : W) (fit : Z.fit w) (c : C) (hc : c ∈ Z.kept w) (j : Option Y) :
    let V := fibre (tag (P := P) ty) j
    (((V.filter (marks Z w c)).card : ℕ) : ℝ) ≤ extra J' j * V.card := by
  intro V
  cases j with
  | none =>
    have zero : V.filter (marks Z w c) = ∅ := by
      ext (p|x) <;> simp only [V,fibre,mem_filter] <;> simp [tag,marks]
    rw [zero,extra,zero_mul,card_empty,Nat.cast_zero]
  | some y =>
    let T := (fibre ty y).filter
      fun x => ∃ i, Z.active w i ∧ Z.marks i (.inr (G.lift (Z.schedule w) (ty x) c,x))
    have cover : V.filter (marks Z w c) ⊆ T.image Sum.inr := by
      rintro (p|x) h
      · exact False.elim (mem_filter.mp h).2
      · obtain ⟨hv,hm⟩ := mem_filter.mp h
        have hxy : ty x = y := Option.some.inj (mem_filter.mp hv).2
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxy⟩,hm⟩,rfl⟩
    have le : (fibre ty y).card ≤ V.card := by
      apply card_le_card_of_injOn Sum.inr _ Sum.inr_injective.injOn
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,congrArg some (mem_filter.mp hx).2⟩
    rw [extra,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right J' ((card_le_card cover).trans card_image_le)).trans
      ((thin w fit c hc y).trans le)

section Response
variable [Fintype C] [Fintype K] [Fintype Y] [Nonempty C]
    [DecidableEq C] [DecidableEq K] [DecidableEq P] [DecidableEq X]

/-- Once physical losses are fixed, any further exceptional set of
fewer than h units can be omitted from a usable record. The property
is required once, for the set of units with any failed mask pattern. -/
theorem response (Z : Outer G ty W P A V s t L price H)
    (E' : Ω → Finset (Object C K P X)) (x : Ω) (p q : Option Y → ℝ)
    {J J' h : ℕ} (hj' : 0 < J') (_hj : 0 < J) (room : 2*h ≤ H)
    (thin : Z.thin J') (gap : ∀ j, p j + 2/J + extra J' j ≤ q j)
    (ok : ¬excess (list ty) (p ∘ slotKind) J (fun i z => i ∈ E' z) h x) :
    ∀ z, ∀ I : Finset C, I.card < h →
      ∃ w, Z.fit w ∧ Z.schedule w = z ∧ Disjoint I (Z.kept w) ∧
        ∀ c ∈ Z.kept w, Fits (tag ty) q (presented Z (E' x) w c) := by
  let F : Object C K P X → Ω → Prop := fun i z => i ∈ E' z
  intro s I hi
  obtain ⟨E, he, bound⟩ :=
    force_spoils (list ty) (p ∘ slotKind) F (holder G s) x ok
  have cap : (I ∪ E).card ≤ H := by
    have := card_union_le I E
    omega
  obtain ⟨w, fit, ws, off⟩ := Z.remove s (I ∪ E) cap
  refine ⟨w, fit, ws, disjoint_left.mpr fun c hc h => off _ (mem_union_left _ hc) h, ?_⟩
  intro c hc j
  let V := fibre (tag (P := P) ty) j
  let B := V.filter (fun i => F (putG G ty s c i) x)
  let M := V.filter (fun i => marks Z w c i)
  have sub : V ∩ presented Z (E' x) w c ⊆ B ∪ M := by
    intro i hi
    obtain ⟨hV, hL⟩ := mem_inter.mp hi
    rw [mem_presented, ws] at hL
    exact mem_union.mpr (hL.imp (fun h => mem_filter.mpr ⟨hV,h⟩)
      (fun h => mem_filter.mpr ⟨hV,h⟩))
  let n := dest G s c j
  have notin : holder G s n ∉ E := by
    rw [show holder G s n = c from holder_dest _ _ _ _]
    exact fun h => off _ (mem_union_right _ h) hc
  let U := (fibre (list (P := P) ty) n).filter (fun o => F o x)
  have size : B.card ≤ U.card := by
    apply card_le_card_of_injOn (putG G ty s c) _ (put_inj _ _ _).injOn
    intro i hi
    obtain ⟨hh, hf⟩ := mem_filter.mp hi
    have hj' := (mem_filter.mp hh).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [at_list, hj']⟩, hf⟩
  have small : (B.card : ℝ) ≤ (p j + 2/J) * V.card := by
    have hb := bound n notin
    have eq : (fibre (list (P := P) ty) n).card = V.card :=
      (slot_length _ _).trans (by rw [show slotKind n = j from kind_dest _ _ _ _])
    apply (Nat.cast_le.mpr size).trans
    unfold Function.comp at hb
    rw [eq, show slotKind n = j from kind_dest _ _ _ _] at hb
    convert hb using 3 <;> first | rfl | (ext o; simp [U])
  have few : (M.card : ℝ) ≤ extra J' j * V.card := thin_marks Z hj' thin w fit c hc j
  have pay : (load (tag ty) (presented Z (E' x) w c) j : ℝ) ≤ B.card + (M.card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le B M)
  apply pay.trans
  calc
    _ ≤ (p j + 2/J) * V.card + extra J' j * V.card := add_le_add small few
    _ = (p j + 2/J + extra J' j) * V.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (gap j) (Nat.cast_nonneg _)

end Response

end Slots.Together
end
