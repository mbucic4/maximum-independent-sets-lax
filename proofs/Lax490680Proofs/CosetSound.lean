/-
Scalar soundness from predictions on uniformly random lines.
A single choice of direction works for all six univariate checks
at the prescribed grid point. A different direction is allowed for
each grid point. Predicted wire values remain common to all checks.
-/
import Lax490680Proofs.CosetPoly

namespace Lax490680Proofs

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype A]
  {d k : ℕ}

/-- A successful direction at the base point x has a polynomial of degree
≤2d giving the predicted value and missing at most 1/16 of the line. -/
def Good (d : ℕ) (W pred : A → F) (x v : A) : Prop :=
  ∃ f : F → F, Small (2*d) f ∧ f 0 = pred x ∧
    16 * (univ.filter fun t : F => W (x+t • v) ≠ f t).card ≤ Fintype.card F

/-- Uniform guarantee at every base point, including the zero direction
in the denominator when counting exceptional directions. -/
def Predicts (d : ℕ) (W pred : A → F) : Prop :=
  ∀ x : A, 64 * (univ.filter fun v : A => ¬Good d W pred x v).card ≤ Fintype.card A

/-- Passing the scalar equation at a pair (X,L). -/
def Accepts (H : Triple A → F → F → F → F) (f : A → F)
    (R : Triple A × Triple A → F) (p : Triple A × Triple A) : Prop :=
  H p.1 (f p.1.1) (f p.1.2.1) (f p.1.2.2) = R (p.1,p.2+p.1) - R p

/-- Shearing the two direction vectors preserves the uniform law. -/
def shear (Y : Type) [AddCommGroup Y] : Y × Y ≃ Y × Y where
  toFun p := (p.1,p.2+p.1)
  invFun p := (p.1,p.2-p.1)
  left_inv p := by simp
  right_inv p := by simp

omit [Field F] in
lemma as_cost4 {p : F → Prop} (hp : 16 * miss p ≤ Fintype.card F) : Cost p 4 := by
  unfold Cost
  omega

omit [Field F] in
lemma as_cost8 {p : F → Prop} (hp : 8 * miss p ≤ Fintype.card F) : Cost p 8 := by
  unfold Cost
  omega

variable {f pred : A → F} {R guess : Triple A × Triple A → F}
  {H : Triple A → F → F → F → F}

end MaximumTransversals.Scalar.Coset
