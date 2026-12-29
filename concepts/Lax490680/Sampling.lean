import Lax490680.Coding

/-!
---
title: Rounding weighted tests to a fixed number of copies
type: lemma
---
Suppose a distribution on clauses is given for each sender. If each
support has size less than $|D|/(2Q)$, we can assign clauses to $|D|$
copies per sender so that perfect acceptance is preserved. Any assignment
rejected with weight at least $1/Q$ when the sender is active now fails
on more than $|D|/(2Q)$ copies.
-/

namespace Lax490680.Sampling
open Finset Lax490680.Coding
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D]
noncomputable def support (μ : I → ℝ) : Finset I := univ.filter (fun i => 0 < μ i)

axiom install {C B : Type} (μ : C → I → ℝ) (q : C → I → Clause B)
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
        ∃ bad : Finset D, faults ≤ bad.card ∧ ∀ d ∈ bad, ¬Holds m (placed c d)

end Lax490680.Sampling
