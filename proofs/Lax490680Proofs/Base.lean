import Lax490680Proofs.Avoidance
import Lax490680Proofs.Seed

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.Base

theorem seed_tolerance {E F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype E] [DecidableEq E] [Nonempty E]
    {h : ℕ} (size : h*h < Fintype.card E) (p : E → F) (inj : Function.Injective p)
    (P : Finset (Seed.Vertex (F × F × F) E F F)) (few : P.card ≤ h) :
    Realizes (Seed.G (Seed.arrays p)) (Seed.G (Seed.arrays p)).indepNum P := by
  obtain ⟨S,ind,out,number,_⟩ := Seed.finite_seed size p inj P few
  exact ⟨S,ind,number,out⟩

end MaximumTransversals.Base
