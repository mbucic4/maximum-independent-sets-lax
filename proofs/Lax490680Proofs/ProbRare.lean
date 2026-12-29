import Lax490680Proofs.ProbLaw

namespace Lax490680Proofs

/-!
## Conditional bounds for sampling without replacement

An event with support B is rare if its upper bound remains valid under
any increasing conditioning on coordinates outside B. The swap argument
for a single erasure and all subsequent counting use only finite sums.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Shuffles

section Events
variable {Ω A I : Type} [Fintype Ω] {Z : Ω → Finset A}
  {U V : Finset A} {F G : Ω → Prop} {p q : ℝ}

/-- The event increases with losses inside B and ignores losses elsewhere. -/
def Inside (Z : Ω → Finset A) (B : Finset A) (F : Ω → Prop) : Prop :=
  ∀ x y, (∀ a ∈ B, a ∈ Z x → a ∈ Z y) → F x → F y

/-- The event increases with losses outside B and ignores losses in B. -/
def Outside (Z : Ω → Finset A) (B : Finset A) (F : Ω → Prop) : Prop :=
  ∀ x y, (∀ a ∉ B, a ∈ Z x → a ∈ Z y) → F x → F y

/-- Upper bound stable under external increasing conditioning. -/
structure Rare (Z : Ω → Finset A) (B : Finset A) (F : Ω → Prop) (p : ℝ) : Prop where
  inside : Inside Z B F
  bound : ∀ G, Outside Z B G → chance (fun x => F x ∧ G x) ≤ p * chance G

omit [Fintype Ω] in
lemma Inside.extend (h : Inside Z U F) (sub : U ⊆ V) : Inside Z V F :=
  fun x y hxy => h x y (fun a ha => hxy a (sub ha))

omit [Fintype Ω] in
lemma Outside.restrict (h : Outside Z V F) (sub : U ⊆ V) : Outside Z U F :=
  fun x y hxy => h x y (fun a ha => hxy a (fun h => ha (sub h)))

omit [Fintype Ω] in
lemma Outside.and (h : Outside Z U F) (h' : Outside Z U G) :
    Outside Z U (fun x => F x ∧ G x) :=
  fun x y hxy hfg => ⟨h x y hxy hfg.1, h' x y hxy hfg.2⟩

omit [Fintype Ω] in
lemma Inside.away (h : Inside Z U F) (d : Disjoint U V) : Outside Z V F :=
  fun x y hxy => h x y (fun a ha => hxy a (disjoint_left.mp d ha))

lemma Rare.upper [Nonempty Ω] (h : Rare Z U F p) : chance F ≤ p := by
  simpa only [and_true, certain, mul_one] using
    h.bound (fun _ => True) (fun _ _ _ _ => trivial)

lemma Rare.extend (h : Rare Z U F p) (sub : U ⊆ V) : Rare Z V F p :=
  ⟨h.inside.extend sub, fun _ hg => h.bound _ (hg.restrict sub)⟩

lemma Rare.relax (h : Rare Z U F p) (le : p ≤ q) : Rare Z U F q :=
  ⟨h.inside, fun G hg => (h.bound G hg).trans (mul_le_mul_of_nonneg_right le (nonneg G))⟩

lemma Rare.equiv (h : Rare Z U F p) (he : ∀ x, F x ↔ G x) : Rare Z U G p :=
  (show F = G from funext fun x => propext (he x)) ▸ h

lemma Rare.join (B : Finset I) (E : I → Ω → Prop)
    (h : ∀ i ∈ B, Rare Z U (E i) p) :
    Rare Z U (fun x => ∃ i ∈ B, E i x) (B.card * p) := by
  constructor
  · rintro x y hxy ⟨i, hi, he⟩
    exact ⟨i, hi, (h i hi).inside x y hxy he⟩
  · intro G hg
    rw [mul_assoc]
    have sub : ∀ x, (∃ i ∈ B, E i x) ∧ G x → ∃ i ∈ B, E i x ∧ G x := by
      rintro x ⟨⟨i, hi, he⟩, hx⟩
      exact ⟨i, hi, he, hx⟩
    exact (mono sub).trans
      (join_bound B (fun i x => E i x ∧ G x) (fun i hi => (h i hi).bound G hg))

/-- The other direction of double counting for the swap estimate. -/
lemma pack (U : Finset I) (F : Ω → Prop) (G : I → Ω → Prop) (b : ℝ)
    (h : ∀ x, ((U.filter (fun i => G i x)).card : ℝ) ≤ b * flag (F x)) :
    ∑ i ∈ U, chance (G i) ≤ b * chance F := by
  unfold chance
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← mul_assoc, sum_comm (s := U), mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have bound : (∑ i ∈ U, flag (G i x)) = ((U.filter (fun i => G i x)).card : ℝ) :=
    sum_boole (fun i => G i x) U
  rw [bound]
  exact h x

end Events

section Swaps
variable {A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]
  {name : A → J} {q : J → ℝ}

/-- One loss is rare even after conditioning on an arbitrary increasing
event which ignores it. The exchange may add the loss b outside {a}. -/
theorem atom (name : A → J) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) (a : A) :
    Rare (sample name q) {a} (fun π => a ∈ sample name q π) (q (name a)) := by
  refine ⟨fun _ _ h => h a (mem_singleton_self _), ?_⟩
  intro G hg
  let B := fibre name (name a)
  let Z := sample name q
  let H := fun b π => b ∈ Z π ∧ G π
  have hp : 0 < (B.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
  have sw (b : A) (hb : b ∈ B) : chance (H a) ≤ chance (H b) := by
    let τ := exchange name a b (mem_filter.mp hb).2
    rw [← perm (Equiv.mulRight τ) (H b)]
    apply mono
    rintro π ⟨ha, he⟩
    have move : b ∈ Z (π * τ) := by
      apply mem_discard.mpr
      change π.val (Equiv.swap a b b) ∈ _
      rw [Equiv.swap_apply_right]
      exact mem_discard.mp ha
    refine ⟨move, hg π (π*τ) ?_ he⟩
    intro x hxa hx
    by_cases hxb : x = b
    · exact hxb.symm ▸ move
    · apply mem_discard.mpr
      change π.val (Equiv.swap a b x) ∈ _
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hxa (mem_singleton.mpr h)) hxb]
      exact mem_discard.mp hx
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ _b ∈ B, chance (H a) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ B, chance (H b) := sum_le_sum sw
    _ ≤ (q (name a) * B.card) * chance G := by
      apply pack
      intro π
      by_cases hgπ : G π
      · have he : @Finset.filter A (fun b => H b π) (fun _ => Classical.propDecidable _) B = B ∩ Z π := by
          ext x; simp [H, hgπ]
        rw [he, show flag (G π) = 1 by simp [flag, hgπ], mul_one]
        change (load name (discard name (template name q) π) (name a) : ℝ) ≤ _
        rw [load_discard]
        exact template_fits name q hq (name a)
      · simp [H, hgπ, flag]
    _ = _ := by ring

/-- Lower bound needed only once, for the final conversion to hitting.
If the template can pay for α of every list plus |W| other losses,
all prescribed erasures W occur together with probability ≥ α^|W|. -/
theorem contains (name : A → J) (q : J → ℝ) (hq : ∀ j, q j ≤ 1) (W : Finset A)
    {α : ℝ} (ha : 0 ≤ α)
    (room : ∀ j, α * (fibre name j).card + W.card ≤ q j * (fibre name j).card) :
    α^W.card ≤ chance (fun π => W ⊆ sample name q π) := by
  induction W using Finset.induction_on with
  | empty => simp only [card_empty, pow_zero, empty_subset, certain, le_refl]
  | @insert a W hn ih =>
    let B := fibre name (name a)
    let Z := sample name q
    let E := fun π => W ⊆ Z π
    let F := fun π => insert a W ⊆ Z π
    let H := fun b π => E π ∧ b ∉ W ∧ b ∈ Z π
    have hp : 0 < (B.card : ℝ) := by
      exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
    have sw (b : A) (hb : b ∈ B) : chance (H b) ≤ chance F := by
      let τ := exchange name a b (mem_filter.mp hb).2
      rw [← perm (Equiv.mulRight τ) F]
      apply mono
      rintro π ⟨hW, hbW, hbZ⟩
      refine insert_subset_iff.mpr ⟨?_, ?_⟩
      · apply mem_discard.mpr
        change π.val (Equiv.swap a b a) ∈ _
        rw [Equiv.swap_apply_left]
        exact mem_discard.mp hbZ
      · intro x hx
        apply mem_discard.mpr
        change π.val (Equiv.swap a b x) ∈ _
        rw [Equiv.swap_apply_of_ne_of_ne (fun h : x = a => hn (h ▸ hx)) (fun h : x = b => hbW (h ▸ hx))]
        exact mem_discard.mp (hW hx)
    have step : α * chance E ≤ chance F := by
      apply le_of_mul_le_mul_left _ hp
      rw [← mul_assoc, mul_comm (B.card : ℝ) α]
      refine (charge B E H _ ?_).trans ((sum_le_sum sw).trans_eq ?_)
      · intro π he
        have eq : @Finset.filter A (fun b => H b π) (fun _ => Classical.propDecidable _) B = (B ∩ Z π) \ W := by
          ext x; simp [H, he, and_assoc, and_left_comm, and_comm]
        rw [eq]
        have hcap : α * (B.card : ℝ) + W.card ≤ ((B ∩ Z π).card : ℝ) := by
          change _ ≤ (load name (discard name (template name q) π) (name a) : ℝ)
          rw [load_discard, load_template, Nat.cast_min]
          have hr : α * (B.card : ℝ) + (W.card + 1) ≤ q (name a) * B.card := by
            simpa only [B, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one] using room (name a)
          exact le_min (by linarith [mul_le_mul_of_nonneg_right (hq (name a)) hp.le])
            (by linarith [Nat.lt_floor_add_one (q (name a) * B.card)])
        have hsum : ((B ∩ Z π).card : ℝ) ≤ (((B ∩ Z π) \ W).card : ℝ) + W.card := by
          have hr := card_sdiff_add_card_inter (B ∩ Z π) W
          have hu := card_le_card (show (B ∩ Z π) ∩ W ⊆ W from inter_subset_right)
          exact_mod_cast (show (B ∩ Z π).card ≤ ((B ∩ Z π) \ W).card + W.card by omega)
        linarith
      · rw [sum_const, nsmul_eq_mul]
    rw [card_insert_of_notMem hn, pow_succ']
    apply (mul_le_mul_of_nonneg_left (ih ?_) ha).trans step
    intro j
    have h := room j
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one] at h
    linarith

end Swaps

end MaximumTransversals.Prob
end
