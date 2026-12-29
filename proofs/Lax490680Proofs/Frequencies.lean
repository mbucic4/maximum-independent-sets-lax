/-
"Linear transversals via nested blocks", Sections 1 and 6.
A stand-alone finite calculation for assigning short clauses to physical blocks.
The type I indexes occurrences, so equal clauses need not be merged. Zero
masses are allowed but never assigned. All estimates hold simultaneously
for every set of false occurrences, hence for every possible table.

Section 1 uses distribute and install. Section 6 uses encode_iff for honest
tables, and false_clause, draw_law and sample to derive sample_circuit.
All gates in one sampled circuit use one private wiring and read the actual
shared input bits. Different tapes may have different numbers of gates.

Only Mathlib is imported. The graph operation, field test, circuit size and
asymptotic choice of parameters are separate from these finite statements.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

import Lax490680.Sampling

namespace Lax490680Proofs

open Finset
open scoped Classical
namespace ShortClauses.Frequencies

variable {I D : Type} [Fintype I] [Fintype D]

/-- The positive part of the finite distribution. -/
noncomputable def support (μ : I → ℝ) : Finset I := univ.filter (fun i => 0 < μ i)

/-- Place one supported occurrence on each physical block in D, first filling
the floor quotas and then any leftover blocks. For every set of total mass at
least ω the number assigned is strictly greater than ω times half the volume. -/
theorem distribute [DecidableEq I] (μ : I → ℝ) (mass : ∑ i, μ i = 1) (pos : ∀ i, 0 ≤ μ i)
    (ω : ℝ) (room : ((support μ).card : ℝ) < ω * Fintype.card D / 2) :
    ∃ assign : D → I, (∀ d, 0 < μ (assign d)) ∧
      (∀ i, ⌊(Fintype.card D : ℝ) * μ i⌋₊ ≤ (univ.filter (fun d => assign d = i)).card) ∧
      ∀ s : Finset I, ω ≤ ∑ i ∈ s, μ i →
        ω * Fintype.card D / 2 < ((univ.filter (fun d => assign d ∈ s)).card : ℝ) := by
  let r := (Fintype.card D : ℝ)
  let n (i : I) := ⌊r * μ i⌋₊
  have rpos : 0 ≤ r := Nat.cast_nonneg _
  have fit : Fintype.card (Σ i, Fin (n i)) ≤ Fintype.card D := by
    have rb : (∑ i, (n i : ℝ)) ≤ r := by
      calc
        _ ≤ ∑ i, r * μ i := sum_le_sum fun i _ => Nat.floor_le (mul_nonneg rpos (pos i))
        _ = r := by rw [← mul_sum, mass, mul_one]
    simp only [Fintype.card_sigma, Fintype.card_fin]
    unfold r at rb
    exact_mod_cast rb
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le fit
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < μ i := by
    by_contra! h
    exact not_le.mpr zero_lt_one (mass ▸ sum_nonpos (s := univ) (fun i _ => h i))
  let fallback := fun _ : D => i₀
  let a := Function.extend f Sigma.fst fallback
  have supported (d : D) : 0 < μ (a d) := by
    by_cases h : ∃ x, f x = d
    · obtain ⟨⟨i,l⟩,rfl⟩ := h
      rw [show a (f ⟨i,l⟩) = i from f.injective.extend_apply Sigma.fst fallback ⟨i,l⟩]
      apply lt_of_le_of_ne (pos i)
      intro hz
      have hl := l.isLt
      simp [n, ← hz] at hl
    · simpa [a, Function.extend, h, fallback] using hi₀
  have quota (i : I) : n i ≤ (univ.filter (fun d => a d = i)).card := by
    let g : Fin (n i) → D := fun l => f ⟨i,l⟩
    have inj : Function.Injective g := fun _ _ h => eq_of_heq (Sigma.mk.inj (f.injective h)).2
    have inc : univ.image g ⊆ univ.filter (fun d => a d = i) := by
      intro d hd
      obtain ⟨l,_,rfl⟩ := mem_image.mp hd
      exact mem_filter.mpr ⟨mem_univ _, f.injective.extend_apply Sigma.fst fallback ⟨i,l⟩⟩
    simpa [card_image_of_injective _ inj] using card_le_card inc
  refine ⟨a, supported, quota, ?_⟩
  intro s hs
  let t := s ∩ support μ
  have ht : (∑ i ∈ t, μ i) = ∑ i ∈ s, μ i := by
    apply sum_subset inter_subset_left
    intro i hi h
    exact le_antisymm (le_of_not_gt fun hpos =>
      h (mem_inter.mpr ⟨hi, mem_filter.mpr ⟨mem_univ _, hpos⟩⟩)) (pos i)
  have size : (t.card : ℝ) < ω * r / 2 :=
    lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card inter_subset_right)) room
  have estimate : r * (∑ i ∈ t, μ i) ≤
      ((univ.filter (fun d => a d ∈ s)).card : ℝ) + t.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ t, (((univ.filter (fun d => a d = i)).card : ℝ) + 1) := by
        apply sum_le_sum
        intro i _
        exact (Nat.lt_floor_add_one (r * μ i)).le.trans
          (add_le_add_left (Nat.cast_le.mpr (quota i)) 1)
      _ = ((univ.filter (fun d => a d ∈ t)).card : ℝ) + t.card := by
        rw [sum_add_distrib, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
        simp
      _ ≤ _ := by
        apply add_le_add_left
        apply Nat.cast_le.mpr
        apply card_le_card
        intro d hd
        exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_filter.mp hd).2).1⟩
  rw [ht] at estimate
  change ω * r / 2 < _
  linarith [mul_le_mul_of_nonneg_left hs rpos]

/-- A literal requests a specified Boolean value at its address. -/
abbrev Clause (B : Type) := Fin 3 → B × Bool

def Holds {B : Type} (m : B → Bool) (q : Clause B) : Prop :=
  ∃ j, m (q j).1 = (q j).2

/--
---
conclusion: Lax490680.Sampling.install
---
Give a clause of weight $p$ at least $\lfloor p|D|\rfloor$ copies and
fill the remaining positions from the support. Rounding loses at most
one per clause in the support.
-/
theorem install {C B : Type} (μ : C → I → ℝ) (q : C → I → Clause B)
    (mass : ∀ c, ∑ i, μ c i = 1) (pos : ∀ c i, 0 ≤ μ c i)
    (active : (B → Bool) → C → Prop)
    (Q : ℕ) (qp : 0 < Q)
    (room : ∀ c, 2 * Q * (support (μ c)).card < Fintype.card D)
    (reject : ∀ m c, active m c →
      1 / (Q : ℝ) ≤ ∑ i ∈ univ.filter (fun i => ¬Holds m (q c i)), μ c i) :
    ∃ (placed : C → D → Clause B) (faults : ℕ),
      Fintype.card D < 2 * Q * faults ∧
      (∀ m c, (∀ i, 0 < μ c i → Holds m (q c i)) → ∀ d, Holds m (placed c d)) ∧
      ∀ m c, active m c →
        ∃ bad : Finset D, faults ≤ bad.card ∧ ∀ d ∈ bad, ¬Holds m (placed c d) := by
  have pq : (0 : ℝ) < Q := by exact_mod_cast qp
  have scale (k : ℕ) : 1 / (Q : ℝ) * Fintype.card D / 2 < (k : ℝ) ↔
      Fintype.card D < 2 * Q * k := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),
      div_lt_iff₀ pq]
    rw [show (k : ℝ) * 2 * Q = 2 * Q * k by ring]
    norm_cast
  have enough (c : C) : ((support (μ c)).card : ℝ) < 1 / (Q : ℝ) * Fintype.card D / 2 := by
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      lt_div_iff₀ pq]
    rw [show ((support (μ c)).card : ℝ) * 2 * Q = 2 * Q * (support (μ c)).card by ring]
    exact_mod_cast room c
  choose a ha using fun c => distribute (μ c) (mass c) (pos c) _ (enough c)
  let faults := Fintype.card D / (2 * Q) + 1
  have two : 0 < 2 * Q := Nat.mul_pos (by decide) qp
  refine ⟨fun c d => q c (a c d), faults, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm (2 * Q)]
    exact (Nat.div_lt_iff_lt_mul two).mp (Nat.lt_succ_self _)
  · intro m c ok d
    exact ok _ ((ha c).1 d)
  · intro m c act
    let s := univ.filter (fun i => ¬Holds m (q c i))
    have low := (scale _).mp ((ha c).2.2 s (reject m c act))
    refine ⟨univ.filter (fun d => a c d ∈ s), ?_, ?_⟩
    · rw [Nat.mul_comm (2 * Q)] at low
      exact (Nat.div_lt_iff_lt_mul two).mpr low
    · exact fun _ hd => (mem_filter.mp (mem_filter.mp hd).2).2

/-- A deterministic two-input gate with all wires addressed in the same table.
An ignored input can implement a unary or constant operation. -/
structure Gate (B : Type) where
  x : B
  y : B
  out : B
  op : Bool → Bool → Bool

/-- Four clauses per gate, indexed by the two input values, and one unit
clause (repeated three times) for the required output. -/
def encode {B G : Type} (gs : G → Gate B) (out : B) : Option (G × Bool × Bool) → Clause B
  | none => fun _ => (out, true)
  | some (g, a, b) => fun j =>
    if j = 0 then ((gs g).x, !a)
    else if j = 1 then ((gs g).y, !b)
    else ((gs g).out, (gs g).op a b)

/-- A wire labelling satisfies all the clauses exactly when it certifies an
accepting computation. In particular any incorrectly labelled gate forces a
false clause, even if some input addresses coincide. -/
theorem encode_iff {B G : Type} (gs : G → Gate B) (out : B) (m : B → Bool) :
    (∀ j, Holds m (encode gs out j)) ↔
      m out = true ∧ ∀ g, m (gs g).out = (gs g).op (m (gs g).x) (m (gs g).y) := by
  constructor
  · intro h
    refine ⟨by simpa [Holds, encode] using h none, ?_⟩
    intro g
    obtain ⟨j,hj⟩ := h (some (g, m (gs g).x, m (gs g).y))
    fin_cases j <;> simp [encode] at hj
    exact hj
  · rintro ⟨z,correct⟩ (_ | ⟨g,a,b⟩)
    · exact ⟨0,z⟩
    have flip {u v : Bool} (h : u ≠ v) : u = !v := by
      cases u <;> cases v <;> simp_all
    by_cases hx : m (gs g).x = a
    · by_cases hy : m (gs g).y = b
      · exact ⟨2, by simpa [encode,hx,hy] using correct g⟩
      · exact ⟨1, by simpa [encode] using flip hy⟩
    · exact ⟨0, by simpa [encode] using flip hx⟩

section Sampling
variable {R : Type} [Fintype R] {J : R → Type}
  [∀ t, Fintype (J t)] [∀ t, Nonempty (J t)]

/-- A random tape t is followed by a uniform choice among its own clauses J t.
The different tapes may have different numbers of clauses. -/
noncomputable def draw (p : R → ℝ) (x : Σ t, J t) : ℝ :=
  p x.1 / Fintype.card (J x.1)

end Sampling

end ShortClauses.Frequencies
