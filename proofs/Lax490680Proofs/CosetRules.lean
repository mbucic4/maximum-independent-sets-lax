/-
A local rule is a quadratic containing an input square and a product
of the predecessor wires. Interpolate one rule per grid triple.
-/
import Lax490680Proofs.CosetSound
import Lax490680Proofs.CosetSplit

namespace Lax490680Proofs

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A I : Type} [Field F] [AddCommGroup A] [Module F A] {D : Finset F}
    {d k n : ℕ}

structure Rule (F : Type) where
  c₀ : F
  c₁ : F
  c₂ : F
  c₃ : F
  c₄ : F
  c₅ : F

namespace Rule

def eval (C : Rule F) (x y z : F) : F :=
  C.c₀ + C.c₁*x + C.c₂*y + C.c₃*z + C.c₄*x*x + C.c₅*y*z

lemma small (C : Rule F) {x y z : F → F}
    (hx : Small n x) (hy : Small n y) (hz : Small n z) :
    Small (2*n) (fun t => C.eval (x t) (y t) (z t)) :=
  sm_add (sm_add (sm_add (sm_add (sm_add
    (sm_const C.c₀ _)
    (sm_le (sm_mul (sm_const C.c₁ 0) hx) (by omega)))
    (sm_le (sm_mul (sm_const C.c₂ 0) hy) (by omega)))
    (sm_le (sm_mul (sm_const C.c₃ 0) hz) (by omega)))
    (sm_le (sm_mul (sm_mul (sm_const C.c₄ 0) hx) hx) (by omega)))
    (sm_le (sm_mul (sm_mul (sm_const C.c₅ 0) hy) hz) (by omega))

variable [Fintype I]

lemma fits (C : Rule F) {x y z : A → F} {a : Axes I A F} {c : Address I D}
    (hx : Fits a c n x) (hy : Fits a c n y) (hz : Fits a c n z) :
    Fits a c (2*n) (fun t => C.eval (x t) (y t) (z t)) :=
  Fits.add (Fits.add (Fits.add (Fits.add (Fits.add
    (Fits.const C.c₀ _)
    (Fits.le (Fits.mul (Fits.const C.c₁ 0) hx) (by omega)))
    (Fits.le (Fits.mul (Fits.const C.c₂ 0) hy) (by omega)))
    (Fits.le (Fits.mul (Fits.const C.c₃ 0) hz) (by omega)))
    (Fits.le (Fits.mul (Fits.mul (Fits.const C.c₄ 0) hx) hx) (by omega)))
    (Fits.le (Fits.mul (Fits.mul (Fits.const C.c₅ 0) hy) hz) (by omega))

end Rule

abbrev Tr (I : Type) := I ⊕ I ⊕ I
abbrev Data (I : Type) {F : Type} (D : Finset F) := Address (Tr I) D → Rule F

def first (c : Address (Tr I) D) : Address I D := fun i => c (Sum.inl i)
def second (c : Address (Tr I) D) : Address I D := fun i => c (Sum.inr (Sum.inl i))
def third (c : Address (Tr I) D) : Address I D := fun i => c (Sum.inr (Sum.inr i))

/-- The gate equations read on the finite grid, before interpolation. -/
def Satisfies (C : Data I D) (w : Address I D → F) : Prop :=
  ∀ c, (C c).eval (w (first c)) (w (second c)) (w (third c)) = 0

def readback (a : Axes I A F) (p : A → F) (c : Address I D) : F := p (a.point c)

variable [Fintype I]

/-- The extension is the linear combination of the individual rules
using the Lagrange basis, equivalently interpolating their coefficients. -/
def extend (a : Axes I A F) (C : Data I D) (X : Triple A) (x y z : F) : F :=
  ∑ c, a.three.basis c X * (C c).eval x y z

lemma extend_read (a : Axes I A F) (C : Data I D) (c : Address (Tr I) D) (x y z : F) :
    extend a C (a.three.point c) x y z = (C c).eval x y z := by
  simp [extend, Axes.basis_read]

lemma extend_restricted (a : Axes I A F) (C : Data I D) (n : ℕ) :
    Restricted (Fintype.card (Tr I) * (D.card-1)) n (extend a C) := by
  intro X V f g l hf hg hl
  exact sm_sum univ (fun c t => a.three.basis c (X+t • V) * (C c).eval (f t) (g t) (l t))
    (fun c => sm_mul (a.three.basis_line c X V) ((C c).small hf hg hl))

def inserted (a : Axes I A F) (C : Data I D) (f : A → F) (X : Triple A) : F :=
  extend a C X (f X.1) (f X.2.1) (f X.2.2)

/-- The quotient proof for an honest wire table. For each c, the rule
after substitution vanishes at c. Thus its difference from its value at c
is just that rule, and the coordinate factorization in Fits applies. -/
theorem quotients (a : Axes I A F) {C : Data I D} {w : Address I D → F}
    (h : Satisfies C w) :
    Split D a.three (Fintype.card (Tr I) * (D.card-1) - D.card +
                     2 * (Fintype.card I * (D.card-1)))
      (inserted a C (a.interpolate w)) := by
  let f := a.interpolate w
  let U := fun c (X : Triple A) => (C c).eval (f X.1) (f X.2.1) (f X.2.2)
  apply Split.sum univ (fun c X => a.three.basis c X * U c X)
  intro c
  have hx : Fits a.three c (Fintype.card I * (D.card-1)) (fun X => f X.1) :=
    Fits.interpolate a w Prod.fst (fun j => ⟨Sum.inl j, fun _ => rfl⟩)
  have hy : Fits a.three c (Fintype.card I * (D.card-1)) (fun X => f X.2.1) :=
    Fits.interpolate a w (fun X : Triple A => X.2.1)
      (fun j => ⟨Sum.inr (Sum.inl j), fun _ => rfl⟩)
  have hz : Fits a.three c (Fintype.card I * (D.card-1)) (fun X => f X.2.2) :=
    Fits.interpolate a w (fun X : Triple A => X.2.2)
      (fun j => ⟨Sum.inr (Sum.inr j), fun _ => rfl⟩)
  have hu : Fits a.three c (2 * (Fintype.card I * (D.card-1))) (U c) :=
    (C c).fits hx hy hz
  have h0 : U c (a.three.point c) = 0 := by
    change (C c).eval (a.interpolate w (a.point (first c)))
      (a.interpolate w (a.point (second c))) (a.interpolate w (a.point (third c))) = 0
    rw [Axes.interpolate_read,Axes.interpolate_read,Axes.interpolate_read]
    exact h c
  simpa only [h0, sub_zero] using hu.quot

end MaximumTransversals.Scalar.Coset
