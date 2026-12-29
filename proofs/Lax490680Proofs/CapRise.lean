import Lax490680Proofs.CapReserve
import Lax490680Proofs.CapOrd

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

open Board
variable {C W D A Y : Type} {V : C → Prop} {s L t M price gap lim : ℕ}
    {col : A → Y} {bad : Finset A → Prop} [Fintype C] [Fintype D] [Fintype A]
namespace Inner
variable (R : Inner C W D A V s L t M price) (base : Stock A Y col s L bad)
    (large : Fintype.card A ≤ 3*(s-1)) (b : Bool)

theorem build [Nonempty A] (R : Inner C W D A V s L t M price)
    (base : Stock A Y col s L bad)
    (budget : Budget (Fintype.card D) (Fintype.card A) 0 gap lim price)
    (test : ∀ b, Nonempty (Check C W (R.plan b).active gap lim))
    (bal : Balanced col) (large : Fintype.card A ≤ 3*(s-1)) :
    ∃ _ : Stock (Growth V D A) Y (Sum.elim (col ∘ Prod.snd) (colour col))
      t M (faulty V D M bad), ∀ b : Bool, ∃ F :
        Frame A Y (Latent V D) (Gate V D A) col (colour col) s L (t-b.toNat),
        ∀ E, ¬exposed V D M bad E → F.reserves E M := by
  have openOne (j : Bool) : ∃ F :
      Frame A Y (Latent V D) (Gate V D A) col (colour col) s L (t-j.toNat),
      ∀ E, ¬exposed V D M bad E → F.reserves E M := by
    obtain ⟨check⟩ := test j
    obtain ⟨T⟩ := Board.installMachine (R.stack base large j) check budget bal
    exact ⟨narrow (T.frame L),R.reserve base large j T⟩
  choose F works using openOne
  refine ⟨?_,fun j => ⟨F j,works j⟩⟩
  exact {
    graph := fun j => (F j).materialize base
    proper := fun j => (F j).materialize_proper base
    cap := fun j => (F j).materialize_cap base
    sturdy := fun j => stockOf (F j) base (works j)
  }

end Inner

end
end Slots
