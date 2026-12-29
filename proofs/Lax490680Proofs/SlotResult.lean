import Lax490680Proofs.SlotInner
import Lax490680Proofs.VolAssembly
import Lax490680Proofs.VolOpen
import Lax490680Proofs.SampleLift

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots

variable {A Y U D : Type} [Fintype A] [Fintype Y]

def Result (col : A → Y) (s L B v₀ i v y Z k : ℕ) (γ : ℝ) : Prop :=
  ∃ (P X : Type) (_ : Fintype P) (_ : Fintype X) (ty : X → Y) (x : ℕ),
    Equi ty x ∧ FrameSize γ v y (Fintype.card A) (Fintype.card Y) k (Fintype.card P) x ∧
    ∀ j : Bool, ∃ F : Frame A Y P X col ty s L (k+j.toNat), F.Low B v₀ i v y Z

structure Lifted [Fintype U] (col : A → Y) (s L B v : ℕ) (bad : Finset A → Prop)
    (V : U → Prop) (D : Type) [Fintype D] : Prop where
  units : Fintype.card U = 2^(16*v)
  copies : Fintype.card D = (2^(16*v))^B
  count : (univ.filter V).card = 2^(15*v)
  inside : ∀ j : Bool, ∃ F : Frame A Y (Latent V D) (Gate V D A)
      col (Vol.innerTag V D col) s L (raisedValue B v s-j.toNat),
    ∀ E, ¬exposed V D (allowance v) bad E → F.reserves E (allowance v)

end Slots
end
