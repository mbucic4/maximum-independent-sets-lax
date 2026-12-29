import Lax490680.Uniform

/-!
---
title: Many failures in one schedule
type: lemma
---
Give each of $T$ units an independent uniform choice. If each unit fails
with probability at most $p$, the probability of at least $h$ failures
is at most $(Tp)^h$.
-/

namespace Lax490680.Failures
open Finset Lax490680.Uniform
open scoped Classical

variable {Γ C : Type} [Fintype C] [DecidableEq C] [Fintype Γ]

def many (F : C → Γ → Prop) (h : ℕ) (g : C → Γ) : Prop :=
  h ≤ (univ.filter fun c => F c (g c)).card

axiom bound [Nonempty Γ] (F : C → Γ → Prop) (h : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (low : ∀ c, chance (F c) ≤ p) :
    chance (many F h) ≤ (Fintype.card C * p)^h

end Lax490680.Failures
