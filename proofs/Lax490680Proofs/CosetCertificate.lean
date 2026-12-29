/-
Completeness and soundness of the scalar gate equation. Only the
vanishing polynomial must be additive. The field need not be identified
with a particular vector representation of an extension field.
-/
import Lax490680Proofs.CosetRules

namespace Lax490680Proofs

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A I : Type} [Field F] [AddCommGroup A] [Module F A]
    [Fintype I] {D : Finset F} {d : ℕ}

def wireDeg (I : Type) [Fintype I] {F : Type} (D : Finset F) : ℕ :=
  Fintype.card I * (D.card-1)

def coeffDeg (I : Type) [Fintype I] {F : Type} (D : Finset F) : ℕ :=
  Fintype.card (Tr I) * (D.card-1)

def degree (m : ℕ) : ℕ := (3*m)^2-1

end MaximumTransversals.Scalar.Coset
