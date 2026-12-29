import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace Lax490680Proofs

/-!
# Sparse marks in one pool

This proves the deterministic allocation step. A slot has one owner and one
index. Repetitions cost at most d per name on average on sets of at most
2*K names, where D = 4*d in the application. Index losses are adversarial.
-/

namespace MaximumTransversals.Peeling
open Finset

variable {S N I P : Type*}

section Fibers

variable {A B : Finset S} {X Y : Finset N} {f : S → I} {g : S → N}
  [DecidableEq I] [DecidableEq N]

/-- Slots in a given fiber. -/
def fiber (f : S → I) (A : Finset S) (x : I) := A.filter fun a => f a = x

@[simp] theorem mem_fiber {x : I} {a : S} : a ∈ fiber f A x ↔ a ∈ A ∧ f a = x :=
  mem_filter

theorem fiber_mono (f : S → I) {A B : Finset S} (h : A ⊆ B) (x : I) :
    fiber f A x ⊆ fiber f B x := by
  intro a ha
  exact mem_fiber.mpr ⟨h (mem_fiber.mp ha).1, (mem_fiber.mp ha).2⟩

/-- All slots whose index occurs at least twice, including first occurrences. -/
def repeated (f : S → I) (A : Finset S) :=
  A.filter fun a => 1 < (fiber f A (f a)).card

theorem repeated_bound (f : S → I) (A : Finset S) :
    (repeated f A).card + (A.image f).card + (A.image f).card ≤ A.card + A.card := by
  have ha : Set.MapsTo f A (A.image f) := fun _ h => mem_image_of_mem f h
  have hb : Set.MapsTo f (repeated f A) (A.image f) :=
    fun _ h => ha (mem_filter.mp h).1
  have h : ∀ i ∈ A.image f, (fiber f (repeated f A) i).card + 1 + 1 ≤
      (fiber f A i).card + (fiber f A i).card := by
    intro i hi
    have hpos : 0 < (fiber f A i).card := by
      obtain ⟨s, hs, e⟩ := mem_image.mp hi
      exact card_pos.mpr ⟨s, mem_fiber.mpr ⟨hs, e⟩⟩
    by_cases htwo : 1 < (fiber f A i).card
    · have hle := card_le_card (fiber_mono f (show repeated f A ⊆ A from filter_subset _ _) i)
      omega
    · have hzero : (fiber f (repeated f A) i).card = 0 := by
        by_contra hne
        obtain ⟨s, hs⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨hr, e⟩ := mem_fiber.mp hs
        exact htwo (e ▸ (mem_filter.mp hr).2)
      omega
  have hsum := sum_le_sum h
  simp only [sum_add_distrib, fiber, ← card_eq_sum_card_fiberwise ha,
    ← card_eq_sum_card_fiberwise hb, ← card_eq_sum_ones] at hsum
  exact hsum

theorem unique_of_not_repeated {a b : S} (ha : a ∈ A) (hb : b ∈ A)
    (hu : a ∉ repeated f A) (he : f a = f b) : a = b := by
  have h : (fiber f A (f a)).card ≤ 1 :=
    le_of_not_gt fun h => hu (mem_filter.mpr ⟨ha, h⟩)
  exact card_le_one.mp h a (mem_fiber.mpr ⟨ha, rfl⟩) b (mem_fiber.mpr ⟨hb, he.symm⟩)

/-- Slots owned by a given set of names. -/
def owned (g : S → N) (A : Finset S) (X : Finset N) := A.filter fun a => g a ∈ X

@[simp] theorem mem_owned {a : S} : a ∈ owned g A X ↔ a ∈ A ∧ g a ∈ X :=
  mem_filter

theorem owned_mono (g : S → N) (A : Finset S) (h : X ⊆ Y) :
    owned g A X ⊆ owned g A Y := by
  intro a ha
  exact mem_owned.mpr ⟨(mem_owned.mp ha).1, h (mem_owned.mp ha).2⟩

theorem sum_fibers (g : S → N) (A : Finset S) (X : Finset N) :
    ∑ x ∈ X, (fiber g A x).card = (owned g A X).card :=
  sum_card_fiberwise_eq_card_filter _ _ _

theorem many_slots {k : ℕ} (h : ∀ x ∈ X, k ≤ (fiber g A x).card) :
    X.card * k ≤ (owned g A X).card := by
  simpa only [sum_const_nat (f := fun _ => k) (fun _ _ => rfl), sum_fibers] using
    sum_le_sum h

theorem few_slots {k : ℕ} (hx : X.Nonempty) (h : A.card ≤ X.card * k) :
    ∃ x ∈ X, (fiber g A x).card ≤ k := by
  by_contra! hbad
  have ht := many_slots (X := X) (k := k + 1) (g := g) (A := A) hbad
  have ht' : X.card * (k + 1) ≤ A.card := ht.trans (card_filter_le _ _)
  rw [Nat.mul_succ] at ht'
  have := card_pos.mpr hx
  omega

end Fibers

section Allocation

variable [DecidableEq S] [DecidableEq I] [DecidableEq N]
  {A : Finset S} {X Y : Finset N} {f : S → I} {g : S → N} {K d : ℕ}

/-- On all lists of at most 2*K names, the number of slots beyond the first
occurrence of each index is at most d times the number of names. -/
def Sparse (g : S → N) (f : S → I) (A : Finset S) (K d : ℕ) : Prop :=
  ∀ Y : Finset N, Y.card ≤ 2 * K →
    (owned g A Y).card ≤ ((owned g A Y).image f).card + Y.card * d

/-- Allot private slots in a peeling order. At most 2*d slots per name
are missing from the final injective allotment. -/
theorem Sparse.peel (h : Sparse g f A K d) (hy : Y.card ≤ 2 * K) :
    ∃ B ⊆ owned g A Y, Set.InjOn f B ∧ ∀ x ∈ Y, (fiber g A x \ B).card ≤ 2 * d := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases hn : Y.Nonempty
    · have hrep := repeated_bound f (owned g A Y)
      have hd := h Y hy
      have ht : (repeated f (owned g A Y)).card ≤ Y.card * (2 * d) := by
        rw [← Nat.mul_assoc, Nat.mul_comm Y.card 2, Nat.mul_assoc]
        omega
      obtain ⟨x, hx, hc⟩ := few_slots (g := g) hn ht
      obtain ⟨B, hb, hi, hmiss⟩ := ih (Y.erase x) (erase_ssubset hx)
        ((card_le_card (erase_subset _ _)).trans hy)
      let L := fiber g A x \ repeated f (owned g A Y)
      have hB := hb.trans (owned_mono g A (erase_subset x Y))
      have hL : L ⊆ owned g A Y := by
        intro s hs
        obtain ⟨hsA, hsg⟩ := mem_fiber.mp (mem_sdiff.mp hs).1
        exact mem_owned.mpr ⟨hsA, hsg.symm ▸ hx⟩
      have hboth : B ∪ L ⊆ owned g A Y := union_subset hB hL
      refine ⟨B ∪ L, hboth, ?_, ?_⟩
      · intro a ha b hb' he
        have ha' := hboth ha
        have hb'' := hboth hb'
        rcases mem_union.mp ha with haB | haL
        · rcases mem_union.mp hb' with hbB | hbL
          · exact hi haB hbB he
          · exact (unique_of_not_repeated hb'' ha' (mem_sdiff.mp hbL).2 he.symm).symm
        · exact unique_of_not_repeated ha' hb'' (mem_sdiff.mp haL).2 he
      · intro y hY
        by_cases ey : y = x
        · subst y
          refine (card_le_card ?_).trans hc
          intro a ha
          obtain ⟨hax, haout⟩ := mem_sdiff.mp ha
          refine mem_fiber.mpr ⟨?_, (mem_fiber.mp hax).2⟩
          by_contra hgood
          exact haout (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hax, hgood⟩)))
        · exact (card_le_card (sdiff_subset_sdiff (Subset.refl _) subset_union_left)).trans
            (hmiss y (mem_erase.mpr ⟨ey, hY⟩))
    · refine ⟨∅, empty_subset _, ?_, fun _ hx => (hn ⟨_, hx⟩).elim⟩
      simp

/-- All slots whose index is one of the proposed indices. -/
def hits (f : S → I) (A : Finset S) (Z : Finset I) := A.filter fun a => f a ∈ Z

omit [DecidableEq S] in
@[simp] theorem mem_hits {Z : Finset I} {a : S} :
    a ∈ hits f A Z ↔ a ∈ A ∧ f a ∈ Z := mem_filter

omit [DecidableEq S] in
theorem hits_mono (f : S → I) (A : Finset S) {Z W : Finset I} (h : Z ⊆ W) :
    hits f A Z ⊆ hits f A W := by
  intro a ha
  exact mem_hits.mpr ⟨(mem_hits.mp ha).1, h (mem_hits.mp ha).2⟩

/-- Outside names meeting the indices of X in more than 2*d slots. -/
def crowded (g : S → N) (f : S → I) (A : Finset S) (X : Finset N) (d : ℕ) :=
  (A.image g \ X).filter fun x =>
    2 * d < (fiber g (hits f A ((owned g A X).image f)) x).card

/-- All Y-slots hitting X are dispensable when X and Y are disjoint. -/
theorem Sparse.cross (h : Sparse g f A K d) (hy : (X ∪ Y).card ≤ 2 * K)
    (dis : ∀ x ∈ Y, x ∉ X) :
    (owned g (hits f A ((owned g A X).image f)) Y).card ≤ (X ∪ Y).card * d := by
  let L := owned g (hits f A ((owned g A X).image f)) Y
  let V := owned g A (X ∪ Y)
  have hl : L ⊆ V := by
    intro a ha
    obtain ⟨hs, he⟩ := mem_owned.mp ha
    exact mem_owned.mpr ⟨(mem_hits.mp hs).1, mem_union.mpr (.inr he)⟩
  have hre : V.image f ⊆ (V \ L).image f := by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    by_cases hz : s ∈ L
    · obtain ⟨t, ht, et⟩ := mem_image.mp (mem_hits.mp (mem_owned.mp hz).1).2
      refine mem_image.mpr ⟨t, mem_sdiff.mpr ⟨?_, ?_⟩, et⟩
      · exact owned_mono g A subset_union_left ht
      · exact fun htL => dis _ (mem_owned.mp htL).2 (mem_owned.mp ht).2
    · exact mem_image_of_mem f (mem_sdiff.mpr ⟨hs, hz⟩)
  have hb : (V.image f).card ≤ (V \ L).card := (card_le_card hre).trans card_image_le
  have he : V.card ≤ (V.image f).card + (X ∪ Y).card * d := h _ hy
  have hc := card_sdiff_add_card_eq_card hl
  change L.card ≤ _
  omega

/-- The extra names which have to participate in the peeling fit in the
spare capacity. -/
theorem Sparse.crowded_lt (h : Sparse g f A K d) (hk : 0 < K) (hx : X.card ≤ K) :
    (crowded g f A X d).card < K := by
  by_contra! hmany
  obtain ⟨Y, hy, he⟩ := exists_subset_card_eq hmany
  have hdis : ∀ y ∈ Y, y ∉ X :=
    fun _ hy' => (mem_sdiff.mp (mem_filter.mp (hy hy')).1).2
  have hyk : (X ∪ Y).card ≤ 2 * K := by
    have := card_union_le X Y
    omega
  have hl : Y.card * (2*d + 1) ≤ (owned g (hits f A ((owned g A X).image f)) Y).card :=
    many_slots fun _ h' => (mem_filter.mp (hy h')).2
  have hu := (hl.trans (h.cross hyk hdis)).trans (Nat.mul_le_mul_right d hyk)
  rw [he, Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_comm K 2] at hu
  omega

/-- Injective allotment to the requests alone. The bound on outside slots
holds simultaneously for every subset of allotted indices. -/
theorem Sparse.allot (h : Sparse g f A K d) (hk : 0 < K) (hx : X.card ≤ K) :
    ∃ B ⊆ owned g A X, Set.InjOn f B ∧
      (∀ x ∈ X, (fiber g A x \ B).card ≤ 2 * d) ∧
      ∀ Z ⊆ B.image f, ∀ x ∉ X, (fiber g (hits f A Z) x).card ≤ 2 * d := by
  let C := crowded g f A X d
  have hc : C.card < K := h.crowded_lt hk hx
  have hy : (X ∪ C).card ≤ 2 * K := by
    have := card_union_le X C
    omega
  obtain ⟨B, hb, hi, hm⟩ := h.peel hy
  let L := owned g B X
  have hl : L ⊆ owned g A X := by
    intro a ha
    obtain ⟨haB, hax⟩ := mem_owned.mp ha
    exact mem_owned.mpr ⟨(mem_owned.mp (hb haB)).1, hax⟩
  have hlb : L ⊆ B := filter_subset _ _
  refine ⟨L, hl, fun _ hs _ ht => hi (hlb hs) (hlb ht), ?_, ?_⟩
  · intro x hx'
    refine (card_le_card ?_).trans (hm x (mem_union.mpr (.inl hx')))
    intro a ha
    obtain ⟨hax, haout⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hax, fun haB => haout
      (mem_owned.mpr ⟨haB, (mem_fiber.mp hax).2.symm ▸ hx'⟩)⟩
  · intro Z hZ x hnx
    by_cases hxc : x ∈ C
    · refine (card_le_card ?_).trans (hm x (mem_union.mpr (.inr hxc)))
      intro a ha
      obtain ⟨haZ, he⟩ := mem_fiber.mp ha
      obtain ⟨haA, haf⟩ := mem_hits.mp haZ
      obtain ⟨b, hbL, ef⟩ := mem_image.mp (hZ haf)
      refine mem_sdiff.mpr ⟨mem_fiber.mpr ⟨haA, he⟩, ?_⟩
      intro haB
      have eb := hi (hlb hbL) haB ef
      exact hnx ((show g b = x from eb ▸ he) ▸ (mem_owned.mp hbL).2)
    · by_contra! hlarge
      have hZ' := hZ.trans (image_subset_image hl)
      have ht := hlarge.trans_le (card_le_card (fiber_mono g (hits_mono f A hZ') x))
      obtain ⟨a, ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hlarge)
      obtain ⟨haZ, he⟩ := mem_fiber.mp ha
      have hxa : x ∈ A.image g := mem_image.mpr ⟨a, (mem_hits.mp haZ).1, he⟩
      exact hxc (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxa, hnx⟩, ht⟩)

/-- Charging losses. Every failed name consumes at least 2*d distinct lost
indices. The argument counts all the surviving slots before any single
representative for a piece is selected. -/
theorem charge {B : Finset S} {Z : Finset I} (hi : Set.InjOn f B)
    (hmiss : ∀ x ∈ Y, (fiber g A x \ B).card ≤ 2 * d)
    (hfail : ∀ x ∈ Y, ∃ E ⊆ fiber g A x, 4 * d ≤ E.card ∧
      ∀ a ∈ E, a ∈ B → f a ∈ Z) :
    Y.card * (2 * d) ≤ Z.card := by
  have hc : ∀ x ∈ Y, 2 * d ≤ (fiber g (hits f B Z) x).card := by
    intro x hx
    obtain ⟨E, he, hmin, hz⟩ := hfail x hx
    have hsub : E ⊆ (fiber g A x \ B) ∪ fiber g (hits f B Z) x := by
      intro a ha
      by_cases haB : a ∈ B
      · exact mem_union.mpr (.inr (mem_fiber.mpr
          ⟨mem_hits.mpr ⟨haB, hz a ha haB⟩, (mem_fiber.mp (he ha)).2⟩))
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨he ha, haB⟩))
    have ht := (card_le_card hsub).trans (card_union_le _ _)
    have := hmiss x hx
    omega
  have hn := (many_slots hc).trans (show (owned g (hits f B Z) Y).card ≤
    (hits f B Z).card from card_filter_le _ _)
  exact hn.trans (card_le_card_of_injOn f (fun _ ha => (mem_hits.mp ha).2)
    (fun _ ha _ hb => hi (mem_hits.mp ha).1 (mem_hits.mp hb).1))

end Allocation

section Pieces

variable [DecidableEq S] [DecidableEq I] [DecidableEq N] [DecidableEq P]
  {A : Finset S} {X : Finset N} {f : S → I} {g : S → N} {p : S → P} {K d : ℕ}

/-- The slots in a single piece of one name. -/
def piece (g : S → N) (p : S → P) (A : Finset S) (x : N) (b : P) :=
  fiber p (fiber g A x) b

/-- Single-pool theorem in slot form. Y is passed onwards, and W consists
of surviving slots. A selection of one witness per successful piece has
distinct indices and the same outside guarantee. -/
theorem Sparse.pass (h : Sparse g f A K d) (hk : 0 < K) (hd : 0 < d)
    (hx : X.card ≤ K) {Z : Finset I} (hz : Z.card ≤ K * d)
    (hpiece : ∀ x ∈ X, ∀ b : P, 4 * d ≤ (piece g p A x b).card) :
    ∃ Y ⊆ X, Y.card ≤ K / 2 ∧ ∃ W ⊆ A, Set.InjOn f W ∧
      (∀ a ∈ W, f a ∉ Z) ∧
      (∀ x ∈ X \ Y, ∀ b : P, ∃ a ∈ W, g a = x ∧ p a = b) ∧
      ∀ V ⊆ W.image f, ∀ x ∉ X, (fiber g (hits f A V) x).card ≤ 2 * d := by
  classical
  obtain ⟨B, hb, hi, hm, hout⟩ := h.allot hk hx
  let W := B.filter fun a => f a ∉ Z
  let Y := X.filter fun x => ∃ b : P, ¬∃ a ∈ W, g a = x ∧ p a = b
  have hy : Y ⊆ X := filter_subset _ _
  have hw : W ⊆ B := filter_subset _ _
  have hc : Y.card * (2 * d) ≤ Z.card := by
    refine charge hi (fun x h => hm x (hy h)) ?_
    intro x hxy
    obtain ⟨b, hf⟩ := (mem_filter.mp hxy).2
    refine ⟨piece g p A x b, filter_subset _ _, hpiece x (hy hxy) b, ?_⟩
    intro a ha haB
    by_contra haZ
    obtain ⟨hag, hap⟩ := mem_fiber.mp ha
    exact hf ⟨a, mem_filter.mpr ⟨haB, haZ⟩, (mem_fiber.mp hag).2, hap⟩
  have hyk : Y.card ≤ K / 2 := by
    rw [← Nat.mul_assoc] at hc
    have := Nat.le_of_mul_le_mul_right (hc.trans hz) hd
    omega
  refine ⟨Y, hy, hyk, W, hw.trans (hb.trans (filter_subset _ _)),
    fun _ ha _ hb => hi (hw ha) (hw hb), fun _ ha => (mem_filter.mp ha).2, ?_, ?_⟩
  · intro x hx' b
    obtain ⟨hxX, hxY⟩ := mem_sdiff.mp hx'
    by_contra hnone
    exact hxY (mem_filter.mpr ⟨hxX, b, hnone⟩)
  · exact fun V hV => hout V (hV.trans (image_subset_image hw))

end Pieces

section Rows

variable {R : Type*} [DecidableEq R] [DecidableEq N] [DecidableEq P]
  {M : R → N → Finset P} {X Y : Finset N} {U V L : Finset R} {d k K : ℕ}

/-- The distinct pieces marked at x by at least one row of U. -/
def touched (M : R → N → Finset P) (U : Finset R) (x : N) :=
  U.biUnion fun r => M r x

/-- A simultaneous assignment of one distinct row per requested piece.
The values of the assignment outside the requested names are irrelevant. -/
def Serves (M : R → N → Finset P) (X : Finset N) (U : Finset R) : Prop :=
  ∃ row : N → P → R, (∀ x ∈ X, ∀ b, row x b ∈ U ∧ b ∈ M (row x b) x) ∧
    ∀ x ∈ X, ∀ b, ∀ y ∈ X, ∀ c, row x b = row y c → x = y ∧ b = c

omit [DecidableEq N] in
theorem touched_union (M : R → N → Finset P) (U V : Finset R) (x : N) :
    (touched M (U ∪ V) x).card ≤ (touched M U x).card + (touched M V x).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro b hb
  obtain ⟨r, hr, hm⟩ := mem_biUnion.mp hb
  rcases mem_union.mp hr with hr | hr
  · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨r, hr, hm⟩))
  · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨r, hr, hm⟩))

omit [DecidableEq P] in
/-- The assignments from two disjoint pools can be concatenated. -/
theorem Serves.join (h₁ : Serves M (X \ Y) U) (h₂ : Serves M Y V)
    (dis : ∀ r ∈ U, r ∉ V) : Serves M X (U ∪ V) := by
  obtain ⟨a, ha, ia⟩ := h₁
  obtain ⟨b, hb, ib⟩ := h₂
  let row : N → P → R := fun x => if x ∈ Y then b x else a x
  refine ⟨row, ?_, ?_⟩
  · intro x hx c
    by_cases h : x ∈ Y
    · obtain ⟨hr, hm⟩ := hb x h c
      simp only [row, if_pos h]
      exact ⟨mem_union.mpr (.inr hr), hm⟩
    · obtain ⟨hr, hm⟩ := ha x (mem_sdiff.mpr ⟨hx, h⟩) c
      simp only [row, if_neg h]
      exact ⟨mem_union.mpr (.inl hr), hm⟩
  · intro x hx c y hy e he
    by_cases h : x ∈ Y
    · simp only [row, if_pos h] at he
      by_cases h' : y ∈ Y
      · rw [if_pos h'] at he
        exact ib x h c y h' e he
      · rw [if_neg h'] at he
        exact (dis _ (ha y (mem_sdiff.mpr ⟨hy, h'⟩) e).1 (he ▸ (hb x h c).1)).elim
    · simp only [row, if_neg h] at he
      by_cases h' : y ∈ Y
      · rw [if_pos h'] at he
        exact (dis _ (ha x (mem_sdiff.mpr ⟨hx, h⟩) c).1 (he.symm ▸ (hb y h' e).1)).elim
      · rw [if_neg h'] at he
        exact ia x (mem_sdiff.mpr ⟨hx, h⟩) c y (mem_sdiff.mpr ⟨hy, h'⟩) e he

/-- A pool tolerates k lost rows, serves all but K/2 names out of K,
and touches at most 2*d pieces of each outside name. -/
def Stage (M : R → N → Finset P) (V : Finset R) (k K d : ℕ) : Prop :=
  ∀ (L : Finset R), L.card ≤ k → ∀ X : Finset N, X.card ≤ K →
    ∃ Y ⊆ X, Y.card ≤ K / 2 ∧ ∃ U ⊆ V \ L, Serves M (X \ Y) U ∧
      ∀ x ∉ X, (touched M U x).card ≤ 2 * d

end Rows

section Copies

variable {R : Type*} [DecidableEq R] [DecidableEq I] [DecidableEq N] [DecidableEq P]
  {A : Finset S} {X : Finset N} {g : S → N} {p : S → P} {f : S → I}
  {ρ : R → I} {V L : Finset R} {k K d c : ℕ}

/-- Pool marks indexed by the value copied to each row. -/
def marks (g : S → N) (p : S → P) (f : S → I) (A : Finset S) (ρ : R → I)
    (r : R) (x : N) := (fiber g (fiber f A (ρ r)) x).image p

omit [DecidableEq R] in
/-- Every touched piece has a slot hit by a used row. -/
theorem touches_piece (g : S → N) (p : S → P) (f : S → I) (A : Finset S)
    (ρ : R → I) (U : Finset R) (x : N) :
    touched (marks g p f A ρ) U x ⊆ (fiber g (hits f A (U.image ρ)) x).image p := by
  intro b hb
  obtain ⟨r, hr, hm⟩ := mem_biUnion.mp hb
  obtain ⟨a, ha, he⟩ := mem_image.mp hm
  obtain ⟨hf, hg⟩ := mem_fiber.mp ha
  obtain ⟨haA, haf⟩ := mem_fiber.mp hf
  exact mem_image.mpr ⟨a, mem_fiber.mpr
    ⟨mem_hits.mpr ⟨haA, mem_image.mpr ⟨r, hr, haf.symm⟩⟩, hg⟩, he⟩

/-- Every index lost from a pool containing at least c copies of it
charges c distinct row losses. No distribution assumption on losses. -/
theorem copies {J : Finset I} (hc : 0 < c) (hcopies : ∀ i ∈ J, c ≤ (fiber ρ V i).card)
    (hl : L.card ≤ k) (hsize : k ≤ K * d * c) :
    (J \ (V \ L).image ρ).card ≤ K * d := by
  have ht := many_slots (X := J \ (V \ L).image ρ) (A := V) (g := ρ) (k := c)
    (fun i hi => hcopies i (mem_sdiff.mp hi).1)
  have hs : owned ρ V (J \ (V \ L).image ρ) ⊆ L := by
    intro r hr
    obtain ⟨hrV, hrJ⟩ := mem_owned.mp hr
    by_contra hn
    exact (mem_sdiff.mp hrJ).2 (mem_image_of_mem ρ (mem_sdiff.mpr ⟨hrV, hn⟩))
  exact Nat.le_of_mul_le_mul_right
    (((ht.trans (card_le_card hs)).trans hl).trans hsize) hc

/-- The deterministic single-pool conclusion, for any external mark system
agreeing with the specified marks on rows of this pool. -/
theorem Sparse.stage [DecidableEq S] [Nonempty R] {M : R → N → Finset P}
    (h : Sparse g f A K d) (hk : 0 < K) (hd : 0 < d)
    (hpiece : ∀ x : N, ∀ b : P, 4 * d ≤ (piece g p A x b).card)
    (hc : 0 < c) (hcopies : ∀ i ∈ A.image f, c ≤ (fiber ρ V i).card)
    (hsize : k ≤ K * d * c) (hm : ∀ r ∈ V, M r = marks g p f A ρ r) :
    Stage M V k K d := by
  intro L hl X hx
  let Z := A.image f \ (V \ L).image ρ
  have hz : Z.card ≤ K * d := copies hc hcopies hl hsize
  obtain ⟨Y, hy, hyk, W, hw, hi, hsurv, hcover, hout⟩ :=
    h.pass hk hd hx hz (fun x _ => hpiece x)
  let U := (V \ L).filter fun r => ρ r ∈ W.image f
  have hu : U ⊆ V \ L := filter_subset _ _
  have hu' : U.image ρ ⊆ W.image f := by
    intro i hi'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hi'
    exact (mem_filter.mp hr).2
  refine ⟨Y, hy, hyk, U, hu, ?_, ?_⟩
  · have pick : ∀ x : N, ∀ b : P, ∃ r : R, x ∈ X \ Y →
        r ∈ U ∧ ∃ a ∈ W, f a = ρ r ∧ g a = x ∧ p a = b := by
      intro x b
      by_cases hxy : x ∈ X \ Y
      · obtain ⟨a, ha, hag, hap⟩ := hcover x hxy b
        have hlive : f a ∈ (V \ L).image ρ := by
          by_contra hn
          exact hsurv a ha (mem_sdiff.mpr ⟨mem_image_of_mem f (hw ha), hn⟩)
        obtain ⟨r, hr, he⟩ := mem_image.mp hlive
        exact ⟨r, fun _ => ⟨mem_filter.mpr ⟨hr, mem_image.mpr ⟨a, ha, he.symm⟩⟩,
          a, ha, he.symm, hag, hap⟩⟩
      · exact ⟨Classical.arbitrary R, fun hx' => (hxy hx').elim⟩
    let row := fun x b => Classical.choose (pick x b)
    have hrow := fun x b => Classical.choose_spec (pick x b)
    refine ⟨row, ?_, ?_⟩
    · intro x hxy b
      obtain ⟨hr, a, ha, haf, hag, hap⟩ := hrow x b hxy
      refine ⟨hr, ?_⟩
      rw [hm _ (mem_sdiff.mp (hu hr)).1]
      exact mem_image.mpr ⟨a, mem_fiber.mpr ⟨mem_fiber.mpr ⟨hw ha, haf⟩, hag⟩, hap⟩
    · intro x hxy b y hyx e he
      obtain ⟨_, a, ha, haf, hag, hap⟩ := hrow x b hxy
      obtain ⟨_, t, ht, htf, htg, htp⟩ := hrow y e hyx
      have hat := hi ha ht (haf.trans ((congrArg ρ he).trans htf.symm))
      subst t
      exact ⟨hag.symm.trans htg, hap.symm.trans htp⟩
  · intro x hx'
    have hsub : touched M U x ⊆ touched (marks g p f A ρ) U x := by
      intro b hb
      obtain ⟨r, hr, hb'⟩ := mem_biUnion.mp hb
      rw [hm _ (mem_sdiff.mp (hu hr)).1] at hb'
      exact mem_biUnion.mpr ⟨r, hr, hb'⟩
    have hc' := card_le_card (hsub.trans (touches_piece g p f A ρ U x))
    exact (hc'.trans card_image_le).trans (hout _ hu' x hx')

end Copies

section Pools

variable {R : Type*} [Nonempty R] [DecidableEq R] [DecidableEq N] [DecidableEq P]
  {M : R → N → Finset P} {pool : ℕ → Finset R} {X : Finset N} {L V : Finset R}
  {k K d m : ℕ}

/-- The cap vanishes after m halvings. The pool properties can be applied
to any order of fixed disjoint pools, with the same adversarial losses in all. -/
theorem cascade (hcap : K < 2 ^ m) (hV : ∀ j < m, pool j ⊆ V)
    (hdis : ∀ j < m, ∀ i < j, ∀ r ∈ pool j, r ∉ pool i)
    (hs : ∀ j < m, 0 < K / 2 ^ j → Stage M (pool j) k (K / 2 ^ j) d)
    (hl : L.card ≤ k) (hx : X.card ≤ K) :
    ∃ U ⊆ V \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (2 * d) := by
  induction m generalizing V pool X K with
  | zero =>
    rw [pow_zero] at hcap
    have hX : X = ∅ := card_eq_zero.mp (by omega)
    subst X
    exact ⟨∅, empty_subset _, ⟨fun _ _ => Classical.arbitrary R, by simp, by simp⟩,
      by simp [touched]⟩
  | succ m ih =>
    by_cases h0 : K = 0
    · have hX : X = ∅ := card_eq_zero.mp (by omega)
      subst X
      exact ⟨∅, empty_subset _, ⟨fun _ _ => Classical.arbitrary R, by simp, by simp⟩,
        by simp [touched]⟩
    have hstage : Stage M (pool 0) k K d := by
      simpa using hs 0 (Nat.zero_lt_succ _) (by simp [Nat.pos_of_ne_zero h0])
    obtain ⟨Y, hy, hyk, U, hu, hsu, htu⟩ := hstage L hl X hx
    have hcap' : K / 2 < 2 ^ m := by
      rw [pow_succ] at hcap
      omega
    let W := V \ pool 0
    let ps := fun j => pool (j+1)
    have hw : ∀ j < m, ps j ⊆ W := by
      intro j hj r hr
      have hj' := Nat.succ_lt_succ hj
      exact mem_sdiff.mpr ⟨hV _ hj' hr, hdis _ hj' 0 (Nat.zero_lt_succ j) r hr⟩
    have hsep : ∀ j < m, ∀ i < j, ∀ r ∈ ps j, r ∉ ps i :=
      fun _ hj _ hi => hdis _ (Nat.succ_lt_succ hj) _ (Nat.succ_lt_succ hi)
    have hs' : ∀ j < m, 0 < K / 2 / 2 ^ j → Stage M (ps j) k (K / 2 / 2 ^ j) d := by
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hs _ (Nat.succ_lt_succ hj)
    obtain ⟨U', hu', hsu', htu'⟩ := ih hcap' hw hsep hs' hyk
    have hsub : U ∪ U' ⊆ V \ L :=
      union_subset (hu.trans (sdiff_subset_sdiff (hV _ (Nat.zero_lt_succ _)) (Subset.refl _)))
        (hu'.trans (sdiff_subset_sdiff sdiff_subset (Subset.refl _)))
    have hd : ∀ r ∈ U, r ∉ U' :=
      fun _ hr hr' => (mem_sdiff.mp (mem_sdiff.mp (hu' hr')).1).2 (mem_sdiff.mp (hu hr)).1
    refine ⟨_, hsub, hsu.join hsu' hd, ?_⟩
    intro x hnx
    have ht := touched_union M U U' x
    have h1 := htu x hnx
    have h2 := htu' x (fun h => hnx (hy h))
    rw [Nat.succ_mul]
    omega

/-- Deterministic sparse allocation. The slot table and the replication map
can differ across pools. Each active pool needs a sparse table and sufficiently
many copies of each index. A single fixed mark system works for every loss
pattern and every request set, with no restriction on how they are selected. -/
theorem allocation [DecidableEq S] [DecidableEq I]
    (g : S → N) (p : S → P) (A : Finset S) (f : ℕ → S → I) (ρ : ℕ → R → I)
    (c : ℕ → ℕ) (hd : 0 < d) (hcap : k < 2 ^ m)
    (hV : ∀ j < m, pool j ⊆ V)
    (hdis : ∀ j < m, ∀ i < j, ∀ r ∈ pool j, r ∉ pool i)
    (hpiece : ∀ x : N, ∀ b : P, 4 * d ≤ (piece g p A x b).card)
    (hs : ∀ j < m, 0 < k / 2 ^ j →
      Sparse g (f j) A (k / 2 ^ j) d ∧ 0 < c j ∧
      (∀ i ∈ A.image (f j), c j ≤ (fiber (ρ j) (pool j) i).card) ∧
      k ≤ (k / 2 ^ j) * d * c j) :
    ∃ M : R → N → Finset P, ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
      ∃ U ⊆ V \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (2 * d) := by
  classical
  have hpick : ∀ r, ∃ i : ℕ, ∀ j < m, r ∈ pool j → i = j := by
    intro r
    by_cases hr : ∃ i < m, r ∈ pool i
    · obtain ⟨i, hi, hri⟩ := hr
      refine ⟨i, ?_⟩
      intro j hj hrj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hdis j hj i hij r hrj hri).elim
      · exact hij
      · exact (hdis i hi j hij r hri hrj).elim
    · exact ⟨0, fun j hj hrj => (hr ⟨j, hj, hrj⟩).elim⟩
  let a := fun r => Classical.choose (hpick r)
  let M := fun r => marks g p (f (a r)) A (ρ (a r)) r
  have ht : ∀ j < m, 0 < k / 2 ^ j → Stage M (pool j) k (k / 2 ^ j) d := by
    intro j hj hk
    obtain ⟨h, hc, hcopies, hsize⟩ := hs j hj hk
    apply h.stage hk hd hpiece hc hcopies hsize
    intro r hr
    have e : a r = j := Classical.choose_spec (hpick r) j hj hr
    simp only [M, e]
  exact ⟨M, fun _ hl _ hx => cascade hcap hV hdis ht hl hx⟩

end Pools

end MaximumTransversals.Peeling
