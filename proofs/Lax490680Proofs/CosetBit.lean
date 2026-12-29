/-
Field representation of a Boolean symbol.
-/
import Lax490680Proofs.LineSmall

namespace Lax490680Proofs

namespace MaximumTransversals.Scalar.Coset

def bit (F : Type) [Field F] (b : Bool) : F := if b then 1 else 0

lemma bit_injective (F : Type) [Field F] : Function.Injective (bit F) := by
  intro b c h
  cases b <;> cases c <;> simp [bit] at *

end MaximumTransversals.Scalar.Coset
