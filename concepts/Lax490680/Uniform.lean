import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
---
title: Uniform probability on a finite set
type: definition
---
All experiments in the proof are finite. A uniform choice from a product
of finite nonempty sets makes its coordinates independent. We write
$\operatorname{risk}(a)=2^{-a}$.
-/

namespace Lax490680.Uniform
open Finset
open scoped Classical
noncomputable section

def flag (P : Prop) : ℝ := if P then 1 else 0
def chance {Ω : Type} [Fintype Ω] (F : Ω → Prop) : ℝ :=
  (∑ x, flag (F x)) / Fintype.card Ω
abbrev risk (e : ℕ) : ℝ := ((1:ℝ)/2)^e

end

end Lax490680.Uniform
