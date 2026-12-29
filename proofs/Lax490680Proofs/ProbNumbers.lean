import Lax490680Proofs.ProbCount

namespace Lax490680Proofs

/-!
## Numeric interfaces for fixed-size losses
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

/-- Required binary probability exponent at target height y. -/
def score (y Z : ℕ) := y^2 + 2^(y-Z)

/-- Fresh rate for permanent blocks at the level using scale v. -/
def p (B v : ℕ) : ℝ := risk (100*B*v)

/-- Exterior rate increasing with the step number i. -/
def t (B v₀ i : ℕ) : ℝ := p B v₀ / 8 * (2-risk i)

/-- Sufficient parameters for one descending step. The scores are integer
exponents of 1/2. The old score a becomes b on the larger graph. -/
def Drop (T m N H J ℓ a b : ℕ) : Prop :=
  ∃ h d e s u v : ℕ,
    2*h ≤ H ∧ 0 < J ∧ J^2 * s ≤ ℓ ∧
    T ≤ 2^d ∧ d+e ≤ a ∧ b+1 ≤ e*h*m ∧
    N ≤ 2^u ∧ u+v ≤ s ∧ b+1 ≤ v*h

end MaximumTransversals.Prob
end
