/-
The interface between Boolean circuits and the common three-literal
clause table. The acceptance predicates are allowed to over-reject on
the fallback record used when the supplied word does not encode a record.
-/
import Lax490680Proofs.Frequencies
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lax490680.Coding

namespace Lax490680Proofs

open Finset
open scoped Classical
namespace MaximumTransversals.Proximity
export Lax490680.Coding (Circuit)
end MaximumTransversals.Proximity

namespace ShortClauses
open Frequencies MaximumTransversals.Proximity

export Lax490680.Coding (Testable Check)

end ShortClauses
