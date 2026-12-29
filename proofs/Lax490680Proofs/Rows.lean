/-
Quota arithmetic and disjoint rows shared by the two assemblies.
The two targets needed at each scale are consecutive integers.
-/
import Lax490680Proofs.TestRecord
import Lax490680Proofs.PoolSizes
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card

namespace Lax490680Proofs

namespace Nested
open Finset ShortClauses
open scoped Classical
noncomputable section

variable {C R X : Type}

structure Quota (C : Type) [Fintype C] where
  group : Finset C
  h : ℕ
  first : h ≤ group.card
  other : group.card+h ≤ Fintype.card C

namespace Quota
variable [Fintype C] (g : Quota C)

def high := g.group.card - g.h
def low := Fintype.card C - g.group.card - g.h
def admissible (A : Finset C) : Prop :=
  (g.group ∩ A).card = g.high ∧ (A \ g.group).card = g.low

theorem size {A : Finset C} (ha : g.admissible A) :
    A.card + 2*g.h = Fintype.card C := by
  obtain ⟨hl,hr⟩ := ha
  have h := card_inter_add_card_sdiff A g.group
  rw [inter_comm,hl,hr] at h
  have hs := g.first
  have ht := g.other
  unfold high low at h
  omega

theorem pad (D : Finset C) (hD : D.card ≤ g.h) :
    ∃ A : Finset C, g.admissible A ∧ ∀ x ∈ D, x ∉ A := by
  have l : g.high ≤ (g.group \ D).card := by
    unfold high
    exact (Nat.sub_le_sub_left hD _).trans (le_card_sdiff ..)
  have r : g.low ≤ ((univ \ g.group) \ D).card := by
    refine le_trans ?_ (le_card_sdiff ..)
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    exact Nat.sub_le_sub_left hD _
  obtain ⟨I,si,hi⟩ := exists_subset_card_eq l
  obtain ⟨J,sj,hj⟩ := exists_subset_card_eq r
  have eqi : g.group ∩ (I ∪ J) = I := by
    ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨a,b⟩ => b.resolve_right (fun k => (mem_sdiff.mp (mem_sdiff.mp (sj k)).1).2 a),
      fun k => ⟨(mem_sdiff.mp (si k)).1,.inl k⟩⟩
  have eqj : (I ∪ J) \ g.group = J := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨a,b⟩ => a.resolve_left (fun k => b (mem_sdiff.mp (si k)).1),
      fun k => ⟨.inr k,(mem_sdiff.mp (mem_sdiff.mp (sj k)).1).2⟩⟩
  refine ⟨I ∪ J,⟨?_,?_⟩,?_⟩
  · rw [eqi,hi]
  · rw [eqj,hj]
  · intro x hx h
    rcases mem_union.mp h with z|z
    · exact (mem_sdiff.mp (si z)).2 hx
    · exact (mem_sdiff.mp (sj z)).2 hx

end Quota

/-- All senders are in disjoint rows, one sender of each type per row. -/
structure Roster (C R X : Type) where
  e : R × X ↪ C

namespace Roster
variable (b : Roster C R X)

def atUnit (c : C) := Function.partialInv b.e c
def row (c : C) : Option R := (b.atUnit c).map Prod.fst
def sender (c : C) : Prop := ∃ r, b.row c = some r

theorem entry (r : R) (x : X) : b.atUnit (b.e (r,x)) = some (r,x) :=
  Function.partialInv_left b.e.injective _

theorem of_entry {c : C} {p : R × X} (hp : b.atUnit c = some p) :
    b.e p = c := (b.e.injective.isPartialInv _ _).mp hp

theorem owner (r : R) (x : X) : b.row (b.e (r,x)) = some r := by
  simp [row,entry]

theorem of_owner {c : C} {r : R} (h : b.row c = some r) : ∃ x, b.e (r,x) = c := by
  unfold row at h
  obtain ⟨⟨r',x⟩,hp,eq⟩ := Option.map_eq_some_iff.mp h
  change r' = r at eq
  subst r'
  exact ⟨x,b.of_entry hp⟩

def kind [Nonempty X] (c : C) : X :=
  ((b.atUnit c).map Prod.snd).getD (Classical.arbitrary X)

theorem count [Fintype C] [Fintype R] [Fintype X] :
    (univ.filter b.sender).card = Fintype.card R * Fintype.card X := by
  have eq : univ.filter b.sender = univ.image b.e := by
    ext c
    simp only [mem_filter,mem_univ,true_and,sender,mem_image]
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨x,hx⟩ := b.of_owner hr
      exact ⟨(r,x),hx⟩
    · rintro ⟨⟨r,x⟩,rfl⟩
      exact ⟨r,b.owner _ _⟩
  rw [eq,card_image_of_injective _ b.e.injective,card_univ,Fintype.card_prod]

def lost [Fintype C] (A : Finset C) : Finset R :=
  (univ \ A).biUnion fun c => (b.row c).toFinset

theorem intact [Fintype C] {A : Finset C} {r : R} (hr : r ∉ b.lost A)
    {c : C} (hc : b.row c = some r) : c ∈ A := by
  by_contra x
  exact hr (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨mem_univ _,x⟩,by simp [hc]⟩)

theorem loss [Fintype C] {g : Quota C} {A : Finset C} (ha : g.admissible A) :
    (b.lost A).card ≤ 2*g.h := by
  refine le_trans card_biUnion_le ?_
  calc
    _ ≤ ∑ _c ∈ univ \ A, 1 := by
      apply sum_le_sum
      intro c _
      cases b.row c <;> simp
    _ = 2*g.h := by
      simp only [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),card_univ]
      have := g.size ha
      omega

end Roster
end
end Nested
