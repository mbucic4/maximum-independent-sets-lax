/-
Turn the concrete record predicate into bounded circuits for one
common numbered input. Both clause constructions use this theorem.
-/
import Lax490680Proofs.TestRecordSize

namespace Lax490680Proofs
open scoped Classical
namespace ShortClauses
open MaximumTransversals.Proximity

namespace RecordData
variable {S C H J U : Type} [Fintype S] [Fintype C] [Fintype H] [Fintype J] [Fintype U]
  [DecidableEq C] (P : RecordData S C H J U) {n : ℕ}

omit [Fintype J] in
private theorem length (hne : Nonempty (Record P)) (hn : 2 ≤ n)
    (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n)
    (h : Fintype.card H ≤ n) (u : Fintype.card U ≤ n) :
    1 ≤ Fintype.card P.Key ∧ Fintype.card P.Key ≤ n^24 := by
  have t := (P.seats_le hne).trans c
  constructor
  · obtain ⟨w⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨.inl w.schedule⟩
  · simp only [Key, Fintype.card_sum, Fintype.card_prod]
    change Fintype.card (Fin P.high ⊕ Fin P.low) ≤ n at t
    rw [Fintype.card_sum] at t
    have a := Nat.mul_le_mul h u
    have b := Nat.mul_le_mul t c
    calc
      _ ≤ n^2 * 4 := by nlinarith
      _ ≤ n^2 * n^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = n^4 := (pow_add n 2 2).symm
      _ ≤ n^24 := Nat.pow_le_pow_right (by omega) (by decide)

/-- Write the bounded circuits on one common numbered input. -/
theorem testable (hne : Nonempty (Record P)) (hn : 2 ≤ n)
    (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n) (h : Fintype.card H ≤ n)
    (j : Fintype.card J ≤ n) (u : Fintype.card U ≤ n) :
    Testable C (Record P) Record.active (n^24) := by
  obtain ⟨lo,hi⟩ := P.length hne hn s c h u
  let e := Fintype.equivFin P.Key
  let f (z : C) (m : P.Key → Bool) := decide (P.accepts z m)
  refine ⟨_,lo,hi,fun z x => f z (fun a => x (e a)),?_,?_,?_⟩
  · intro z
    have circuit : Circuit P.Key (f z) (n^(2*11+1)) := P.predicate hne hn s c h j u z
    exact (circuit.rename e).weaken (Nat.pow_le_pow_right (by omega) (by decide))
  · intro w
    obtain ⟨m,accept⟩ := P.write w
    refine ⟨fun i => m (e.symm i),fun z off => ?_⟩
    simpa [f] using accept z off
  · intro x
    obtain ⟨w,bad⟩ := P.recover hne (fun a => x (e a))
    exact ⟨w,fun z act => fun ht => bad z act (of_decide_eq_true ht)⟩

end RecordData

end ShortClauses
