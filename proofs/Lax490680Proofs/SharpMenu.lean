import Lax490680Proofs.SamplePresent

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots

variable {S C K Y W D A X : Type}
    {G : Geo S C K Y} {V : C → Prop} {s : C → ℕ} {ty : X → Y}
    {t L price h : ℕ} (O : Outer G ty W D A V s t L price h)
    [Fintype D] [Fintype X]

def Outer.menu (m : ℕ) : Prop :=
  ∀ E z c, ∃ U : Finset (Finset (D ⊕ X)), U.card ≤ 2^m ∧
    ∀ w, O.fit w → O.schedule w = z → c ∈ O.kept w → presented O E w c ∈ U

end Slots
end
