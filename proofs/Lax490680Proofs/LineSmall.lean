/-
Scalar functions represented by a univariate polynomial of bounded degree.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

namespace Lax490680Proofs

namespace MaximumTransversals.Scalar

def Small {F : Type} [Field F] (k : ℕ) (f : F → F) : Prop :=
  ∃ p : Polynomial F, p.natDegree ≤ k ∧ ∀ x, p.eval x = f x

end MaximumTransversals.Scalar
