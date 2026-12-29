import Lax490680.Failures

/-!
---
title: Choosing the placements simultaneously
type: lemma
---
Suppose the exceptional erasure patterns have probability at most
$2^{-b-1}$. For each other pattern, a failed placement needs at least
$h$ failed units in every schedule. Each unit depends on its own
coordinate, and fails with probability at most $2^{-d-e}$. With at
most $2^d$ units per schedule and $eh|S|\ge b+1$, some one placement
has failure probability at most $2^{-b}$ over the erasures.
-/

namespace Lax490680.Amplification
open Lax490680.Uniform Lax490680.Failures

axiom select {Ω Γ C S : Type} [Fintype Ω] [Nonempty Ω] [Fintype Γ] [Nonempty Γ]
    [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] {b d e h : ℕ}
    (problem : (S → C → Γ) → Ω → Prop) (spoil : Ω → Prop)
    (tail : chance spoil ≤ risk (b+1))
    (localBound : ∀ x, ¬spoil x → ∃ bad : S → C → Γ → Prop,
      (∀ s c, chance (bad s c) ≤ risk (d+e)) ∧
      ∀ π, problem π x → ∀ s, many (bad s) h (π s))
    (units : Fintype.card C ≤ 2^d) (amp : b+1 ≤ e*h*Fintype.card S) :
    ∃ π, chance (problem π) ≤ risk b

end Lax490680.Amplification
