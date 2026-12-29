/-
Concrete record version. For t = 2^τ units the uses in the two layouts
have ambient index bound n = t^6. The reciprocal gap can then be
chosen to be (144τ+2)^451 and the table bound to be n^69360.
-/
import Lax490680Proofs.TestExactCommon
import Lax490680Proofs.TestRecordAbility

namespace Lax490680Proofs

namespace ShortClauses

theorem Check.raise_limits {C R : Type} {active : R → C → Prop} {g h m n : ℕ}
    (test : Nonempty (Check C R active g m)) (pos : 0 < g) (gap : g ≤ h) (size : m ≤ n) :
    Nonempty (Check C R active h n) := by
  obtain ⟨K⟩ := test
  let _ := K.fiB
  let _ := K.fiI
  refine ⟨{
    B := K.B
    I := K.I
    bits := K.bits.trans size
    count := K.count.trans size
    record := K.record
    μ := K.μ
    q := K.q
    mass := K.mass
    pos := K.pos
    honest := K.honest
    reject := ?_
  }⟩
  intro m c hc
  exact (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr pos)
    (Nat.cast_le.mpr gap)).trans (K.reject m c hc)

/-- The same finite record predicate as in the graph layouts. -/
theorem record_short {S C H J U : Type} [Fintype S] [Fintype C] [Fintype H] [Fintype J]
    [Fintype U] [DecidableEq C] (P : RecordData S C H J U) (hne : Nonempty (Record P))
    {n : ℕ} (hn : 2 ≤ n) (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n)
    (h : Fintype.card H ≤ n) (j : Fintype.card J ≤ n) (u : Fintype.card U ≤ n) :
    Nonempty (Check C (Record P) Record.active ((Nat.log 2 (n^24)+2)^451) (n^69360)) := by
  have large : n ≤ n^24 := Nat.le_self_pow (by decide) _
  rw [show (69360:ℕ) = 24*2890 by decide,pow_mul]
  exact Lax490680.Coding.common (hn.trans large) (c.trans large) (P.testable hne hn s c h j u)

def AtSize (n gap e : ℕ) : Prop :=
  ∀ (S C H J U : Type) [Fintype S] [Fintype C] [Fintype H] [Fintype J] [Fintype U]
    [DecidableEq C] (P : RecordData S C H J U), Nonempty (Record P) → 2 ≤ n →
    Fintype.card S ≤ n → Fintype.card C ≤ n → Fintype.card H ≤ n →
    Fintype.card J ≤ n → Fintype.card U ≤ n →
    Nonempty (Check C (Record P) Record.active gap (n^e))

set_option exponentiation.threshold 70000 in
theorem record_dyadic {n gap e τ : ℕ} (limit : n ≤ (2^τ)^6)
    (big : (144*τ+2)^451 ≤ gap) (size : 69360 ≤ e) : AtSize n gap e := by
  intro S C H J U _ _ _ _ _ _ P hne hn s c h j u
  have power : n^24 ≤ (2^τ)^(6*24) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left limit _
  have bound : Nat.log 2 (n^24) ≤ 144*τ := by
    rw [← pow_mul] at power
    have := Nat.log_mono_right (b := 2) power
    rw [Nat.log_pow (by decide : 1 < 2)] at this
    omega
  exact Check.raise_limits (record_short P hne hn s c h j u)
    (Nat.pow_pos (Nat.add_pos_right _ (by decide)))
    ((Nat.pow_le_pow_left (Nat.add_le_add_right bound 2) 451).trans big)
    (Nat.pow_le_pow_right (n := n) ((by decide : 0 < 2).trans_le hn) size)

end ShortClauses
