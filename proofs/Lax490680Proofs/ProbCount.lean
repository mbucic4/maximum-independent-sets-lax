import Lax490680Proofs.ProbRare

namespace Lax490680Proofs

/-!
## Exponential upper tails from elementary counting

Charge the first bad object at cost at most n*p/m when at least m
objects among n must be bad. Repeat with that object excluded. An excess
of 2/J times the list length allows J steps per bit of exponent.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

/-- The probability target for an integer exponent. -/
abbrev risk (e : ℕ) : ℝ := ((1:ℝ)/2)^e

lemma risk_mono {a b : ℕ} (h : a ≤ b) : risk b ≤ risk a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma risk_pos (a : ℕ) : 0 < risk a := by unfold risk; positivity

lemma risk_cost {n a e d : ℕ} (hn : n ≤ 2^d) (he : d+e ≤ a) :
    (n : ℝ) * risk a ≤ risk e := by
  calc
    _ ≤ (2:ℝ)^d * risk (d+e) :=
      mul_le_mul (by exact_mod_cast hn) (risk_mono he) (risk_pos _).le (by positivity)
    _ = _ := by unfold risk; rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

lemma risk_add {a b e : ℕ} (ha : e+1 ≤ a) (hb : e+1 ≤ b) :
    risk a + risk b ≤ risk e := by
  apply (add_le_add (risk_mono ha) (risk_mono hb)).trans
  unfold risk
  rw [pow_succ]
  linarith

section Counting

variable {A I Ω : Type} [Fintype Ω] {Z : Ω → Finset A} {U : Finset A}
  {F : I → Ω → Prop} {B : I → Finset A} {S : Finset I}
  {p m r : ℝ}

/-- At least m of the indicated events occur. The real threshold
allows the same induction for integer fault limits and relative errors. -/
def Many (S : Finset I) (F : I → Ω → Prop) (m : ℝ) (x : Ω) : Prop :=
  m ≤ ((S.filter (fun i => F i x)).card : ℝ)

omit [Fintype Ω] in
lemma many_mono {x y : Ω} (h : ∀ i ∈ S, F i x → F i y) :
    Many S F m x → Many S F m y := by
  intro hx
  refine hx.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  obtain ⟨hs, he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hs, h i hs he⟩

omit [Fintype Ω] in
lemma many_remove [DecidableEq I] {x : Ω} (i : I) (h : Many S F m x) :
    Many (S.erase i) F (m-1) x := by
  unfold Many at *
  have hr : (S.filter (fun j => F j x)).card ≤
      ((S.erase i).filter (fun j => F j x)).card + 1 := by
    rw [filter_erase]
    by_cases hi : i ∈ S.filter (fun j => F j x)
    · rw [card_erase_of_mem hi]
      omega
    · rw [erase_eq_of_notMem hi]
      omega
  have hr' : ((S.filter (fun j => F j x)).card : ℝ) ≤
      (((S.erase i).filter (fun j => F j x)).card : ℝ) + 1 := by exact_mod_cast hr
  linarith

/-- At each step of counting, at least m−k+1 choices are available
for the next witness. The increasing external event survives unchanged. -/
theorem rare_many (k : ℕ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (each : ∀ i ∈ S, Rare Z (B i) (F i) p)
    (sub : ∀ i ∈ S, B i ⊆ U)
    (sep : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → Disjoint (B j) (B i))
    (fits : (k : ℝ) ≤ m) (cost : S.card * p ≤ (m + 1 - k) * r) :
    Rare Z U (Many S F m) (r^k) := by
  classical
  induction k generalizing m S with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact many_mono fun i hi => ((each i hi).inside.extend (sub i hi)) x y hxy
    · intro G _
      rw [pow_zero, one_mul]
      exact mono fun _ h => h.2
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact many_mono fun i hi => ((each i hi).inside.extend (sub i hi)) x y hxy
    intro G hg
    let H := fun i x => F i x ∧ (Many (S.erase i) F (m-1) x ∧ G x)
    have h1 (i : I) (hi : i ∈ S) :
        chance (H i) ≤ p * (r^k * chance G) := by
      have off : Outside Z (B i) (Many (S.erase i) F (m-1)) := by
        intro x y hxy
        apply many_mono
        intro j hj
        obtain ⟨hne, hj'⟩ := mem_erase.mp hj
        exact ((each j hj').inside.away (sep i hi j hj' hne)) x y hxy
      have remove : ∀ j ∈ S.erase i, j ∈ S := fun _ h => (mem_erase.mp h).2
      have low : (k : ℝ) ≤ m-1 := by push_cast at fits; linarith
      have smaller : ((S.erase i).card : ℝ) * p ≤ (m-1 + 1 - k) * r := by
        have hn : ((S.erase i).card : ℝ) ≤ S.card :=
          Nat.cast_le.mpr (card_le_card (erase_subset i S))
        have hu := mul_le_mul_of_nonneg_right hn hp
        push_cast at cost
        linarith
      have follow := ih (S := S.erase i) (m := m-1)
        (fun j hj => each j (remove j hj)) (fun j hj => sub j (remove j hj))
        (fun j hj a ha => sep j (remove j hj) a (remove a ha)) low smaller
      exact ((each i hi).bound _ (off.and (hg.restrict (sub i hi)))).trans
        (mul_le_mul_of_nonneg_left (follow.bound G hg) hp)
    have hm : 0 < m := by push_cast at fits; linarith
    apply le_of_mul_le_mul_left _ hm
    calc
      _ ≤ ∑ i ∈ S, chance (H i) := by
        apply charge
        rintro x ⟨hx, hG⟩
        refine hx.trans (Nat.cast_le.mpr (card_le_card ?_))
        intro i hi
        obtain ⟨hs, he⟩ := mem_filter.mp hi
        simp only [mem_filter]
        exact ⟨hs, he, many_remove i hx, hG⟩
      _ ≤ ∑ _i ∈ S, p * (r^k * chance G) := sum_le_sum h1
      _ = S.card * p * (r^k * chance G) := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ m * r * (r^k * chance G) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hr _) (nonneg G))
        exact cost.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hr)
      _ = _ := by rw [pow_succ]; ring

/-- The fault test only needs the union bound at each step. -/
theorem rare_fault (k : ℕ) (hp : 0 ≤ p)
    (each : ∀ i ∈ S, Rare Z (B i) (F i) p)
    (sub : ∀ i ∈ S, B i ⊆ U)
    (sep : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → Disjoint (B j) (B i)) :
    Rare Z U (Many S F k) ((S.card * p)^k) :=
  rare_many k hp (mul_nonneg (Nat.cast_nonneg _) hp) each sub sep le_rfl (by ring_nf; exact le_rfl)

/-- With an additive margin 2/J, every J² objects buy one bit of exponent. -/
theorem rare_tail {J score : ℕ} (hj : 0 < J) (hp : 0 ≤ p) (ht : p ≤ 1)
    (each : ∀ i ∈ S, Rare Z (B i) (F i) p)
    (sub : ∀ i ∈ S, B i ⊆ U)
    (sep : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → Disjoint (B j) (B i))
    (length : J^2 * score ≤ S.card) :
    Rare Z U (Many S F ((p + 2/J) * S.card)) (risk score) := by
  let r := (1 + (1:ℝ)/J)⁻¹
  have hpJ : 0 < (J : ℝ) := by exact_mod_cast hj
  have hr : 0 ≤ r := by unfold r; positivity
  have hh : (J : ℝ) * score ≤ (S.card : ℝ) / J := by
    rw [le_div_iff₀ hpJ]
    rw [show (J : ℝ) * score * J = (J : ℝ)^2 * score by ring]
    exact_mod_cast length
  have hrisk : r^(J*score) ≤ risk score := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (pow_nonneg hr _) _ _
    unfold r
    rw [inv_pow]
    have h := one_add_mul_le_pow (R := ℝ) (a := 1/(J:ℝ))
      (by linarith [show 0 ≤ 1/(J:ℝ) by positivity]) J
    have e : (J:ℝ) * (1/J) = 1 := by field_simp
    rw [e] at h
    rw [← one_div ((1 + 1 / (J:ℝ))^J)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine (rare_many (J*score) hp hr each sub sep ?_ ?_).relax hrisk
  · push_cast
    have hpos := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) S.card)
    have h0 : 0 ≤ (S.card : ℝ) / J := by positivity
    linarith [show (2:ℝ)/J*S.card = 2*((S.card:ℝ)/J) by ring]
  · push_cast
    unfold r
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hle : (S.card : ℝ) / J * p ≤ (S.card : ℝ) / J :=
      mul_le_of_le_one_right (by positivity) ht
    calc
      _ = (S.card : ℝ)*p + (S.card:ℝ)/J*p := by ring
      _ ≤ _ := by linarith [show (2:ℝ)/J*S.card = 2*((S.card:ℝ)/J) by ring]

end Counting

end MaximumTransversals.Prob
end
