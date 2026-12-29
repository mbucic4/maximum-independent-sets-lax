import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace Lax490680Proofs

namespace Nested
open Finset
open scoped Classical

variable {A D C : Type}

noncomputable def subloss [Fintype A] (E : Finset (C × D × A)) (c : C) (d : D) : Finset A :=
  univ.filter (fun a => (c,d,a) ∈ E)

noncomputable def damaged [Fintype C] (bad : C → D → Prop) : Finset C :=
  univ.filter (fun c => ∃ d, bad c d)

def faulty [Fintype A] [Fintype C] (L : ℕ) (bad : Finset A → Prop)
    (E : Finset (C × D × A)) : Prop :=
  L < (damaged (fun c d => bad (subloss E c d))).card

end Nested
