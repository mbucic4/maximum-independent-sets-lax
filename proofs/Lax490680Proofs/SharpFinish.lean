import Lax490680Proofs.SampleLow
import Lax490680Proofs.ProbHits
import Lax490680Proofs.VolFinal

namespace Lax490680Proofs

/-!
## Last conversion from a frame to a graph with large transversals
-/

open MaximumTransversals MaximumTransversals.Prob MaximumTransversals.Shuffles Finset
open scoped Classical
noncomputable section
namespace Slots

/-- A fixed positive ratio for every instance of the potential bound.
The exponent covers both the potential cap and the list length loss. -/
def rate (B v M : ℕ) : ℝ := risk (max (v^M) (4*v)+4 + (100*(2*B)*v+4))

theorem rate_pos (B v M : ℕ) : 0 < rate B v M := risk_pos _

theorem rate_bound {n v y Z M : ℕ} (B : ℕ) (size : n ≤ 2^(y+2)) (base : Z ≤ v^M) :
    rate B v M * n ≤ risk (100*(2*B)*v+4) * ((2^(y-4*v) : ℕ) : ℝ) ∧
    ((100*(2*B)*v+4 : ℕ) : ℝ) * (rate B v M * n) ≤ score y Z := by
  let r := 100*(2*B)*v+4
  let m := max (v^M) (4*v)+4
  let k := y-max (v^M) (4*v)
  have fit : n ≤ 2^m * 2^k := by
    rw [← pow_add]
    exact size.trans (Nat.pow_le_pow_right (by decide) (by unfold m k; omega))
  have small : rate B v M * n ≤ risk r * (2:ℝ)^k := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fit) (rate_pos B v M).le).trans
    push_cast
    change risk (m+r) * _ ≤ _
    unfold risk
    rw [pow_add, mul_mul_mul_comm, ← mul_pow]
    norm_num
  constructor
  · apply small.trans
    apply mul_le_mul_of_nonneg_left _ (risk_pos _).le
    exact_mod_cast Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide)
      (show k ≤ y-4*v by unfold k; omega)
  · have mul : (r:ℝ) * risk r ≤ 1 := by
      simpa only [risk, pow_zero] using risk_cost (a := r) (d := r) (e := 0)
        (Nat.lt_two_pow_self (n := r)).le le_rfl
    apply (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg r)).trans
    rw [← mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) mul).trans ?_
    have h : 2^k ≤ score y Z :=
      (Nat.pow_le_pow_right (by decide) (show k ≤ y-Z by unfold k; omega)).trans
        (Nat.le_add_left _ _)
    exact_mod_cast h

variable {V A Y P X : Type} [Fintype A] [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X]
    [DecidableEq Y] {col : A → Y} {s L k : ℕ} {ty : X → Y} {B v₀ y Z M : ℕ}

/-- The map to objects may identify any number of vertices. -/
theorem Frame.hits [Fintype V] (F : Frame A Y P X col ty s L k)
    (low : F.Low B v₀ 0 v₀ y Z)
    (hz : Z ≤ v₀^M) (len : ListSize v₀ y P ty)
    (n : ℕ) (hn : 0 < n) (size : n ≤ 2^(y+2))
    (G : SimpleGraph V) (atomOf : V → P ⊕ X)
    (cap : G.indepNum ≤ k)
    (lift : ∀ D, F.success D → ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ I.card = k ∧
      ∀ v ∈ I, atomOf v ∉ D) :
    G.indepNum = k ∧ ∀ pins, HitsMax G pins → rate B v₀ M * n ≤ pins.card := by
  obtain ⟨hl, hs⟩ := rate_bound B size hz
  have hh : 0 < rate B v₀ M * n := mul_pos (rate_pos _ _ _) (by positivity)
  have height (j) : rate B v₀ M * n ≤ risk (100*(2*B)*v₀+4) *
      (fibre (tag (P := P) ty) j).card :=
    hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (len j))
      (risk_pos _).le)
  have good (j : Option Y) : 2 * risk (100*(2*B)*v₀+4) ≤
      rates (p B v₀) (exRate B v₀ 0) j ∧ rates (p B v₀) (exRate B v₀ 0) j ≤ 1 := by
    obtain ⟨h1,_,h3,h4⟩ := zero_rates (2*B) v₀
    cases j
    · exact ⟨h1.trans (risk_mono (by nlinarith : 100*B*v₀ ≤ 100*(2*B)*v₀)),risk_top _⟩
    · exact ⟨h3,h4⟩
  exact MaximumTransversals.Prob.hits atomOf (fail := fun E => ¬ F.success E)
    (Frame.low_iff.mp low) good height hs (by omega) hh (fun D ok => lift D (not_not.mp ok)) cap

/-- Realize the remaining slots by the ordinary initial stock. -/
theorem Frame.finish (F : Frame A Y P X col ty s L k)
    (low : F.Low B v₀ 0 v₀ y Z) (base : Stock A Y col s L Finset.Nonempty)
    (hz : Z ≤ v₀^M) (len : ListSize v₀ y P ty)
    (size : Fintype.card P * Fintype.card A + Fintype.card X ≤ 2^(y+3)) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = (Fintype.card P * Fintype.card A + Fintype.card X) ∧
      G.indepNum = k ∧ ∀ pins, HitsMax G pins →
        rate B v₀ M / 2 * (↑(Fintype.card P * Fintype.card A + Fintype.card X : ℕ) : ℝ) ≤ pins.card := by
  obtain ⟨G,cap,lift⟩ := F.realize base
  obtain ⟨opt,hits⟩ := F.hits low hz len (2^(y+2)) (by positivity) le_rfl G
    (Sum.map Prod.fst id) cap lift
  refine ⟨_,inferInstance,G,by rw [Fintype.card_sum,Fintype.card_prod],opt,fun pins hh => ?_⟩
  apply le_trans _ (hits pins hh)
  rw [show y+3 = (y+2)+1 by omega,pow_succ] at size
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr size)
    (rate_pos B v₀ M).le
  push_cast at h ⊢
  linarith

end Slots
end
