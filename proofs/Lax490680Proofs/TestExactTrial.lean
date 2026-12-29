/-
Local tests with their addition traces. A transcript tests every
coordinate and every parameter on its line. Gate equations need only
one further trace, at the sampled ambient point.
-/
import Lax490680Proofs.TestExactSum
import Lax490680Proofs.TestExactGate

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A B I J : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype I] {D T : Finset F} {d n k : ℕ}

abbrev Transcript (J A : Type) {F : Type} (T : Finset F) :=
  (A × A) → J → F → Steps T → F

def samples (T : Finset F) (W : J → A → F) (z : A × A) (j : J) (t : F) (i : T) : F :=
  pick T i t * W j (z.1 + i.val • z.2)

def trial (T : Finset F) (W : J → A → F) : Transcript J A T :=
  fun z j t => trace (samples T W z j t)

def Audit (T : Finset F) (W : J → A → F) (w : Transcript J A T) (z : A × A) : Prop :=
  ∀ j t, Adds (samples T W z j t) (W j (z.1 + t • z.2)) (w z j t)

theorem trial_ok (count : T.card = d+1) {W : J → A → F} (z : A × A)
    (h : Pass d W z) : Audit T W (trial T W) z := by
  intro j t
  rw [interpolate count (fun u : F => W j (z.1 + u • z.2)) (h j) t]
  exact trace_valid (samples T W z j t)

omit [Fintype F] in
theorem Audit.pass (count : T.card = d+1) {W : J → A → F} {w : Transcript J A T}
    {z : A × A} (h : Audit T W w z) : Pass d W z := by
  intro j
  have eq : (fun t : F => W j (z.1+t • z.2)) = (fun t => ∑ i, samples T W z j t i) :=
    funext fun t => (h j t).result
  rw [eq]
  exact sm_sum univ (fun i t => samples T W z j t i) fun i =>
    sm_le (sm_mul (basis count i) (sm_const _ 0)) (by omega)

theorem audit_small [Fintype J] (hn : 2 ≤ n) (hf : Fintype.card F ≤ n)
    (hj : Fintype.card J ≤ n)
    (W : (B → Bool) → J → A → F) (w : (B → Bool) → Transcript J A T)
    (a : ∀ j x l, Symbol n (l+4) (fun m => W m j x))
    (b : ∀ z j t i l, Symbol n (l+4) (fun m => w m z j t i)) (z : A × A) :
    Formula.Small n (k+17) (fun m => Audit T (W m) (w m) z) := by
  have ht : Fintype.card T ≤ n := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans hf
  apply Formula.all hn hj
  intro j
  apply Formula.all hn hf
  intro t
  exact small_trace (d := k) hn hf ht (fun i : T => pick T i t)
    (fun i => a j (z.1 + i.val • z.2) _) (b z j t) (a j (z.1 + t • z.2) (k+7))

abbrev Receipt (I A F : Type) [Fintype I] := Triple A → Steps (Tr I) → F

def terms (a : Axes I A F) (D : Finset F) (G : Tr I → Triple A → F)
    (X : Triple A) (j : Tr I) : F := Z D (a.three.coord j X) * G j X

def bill (a : Axes I A F) (D : Finset F) (G : Tr I → Triple A → F) : Receipt I A F :=
  fun X => trace (terms a D G X)

def Confirm (a : Axes I A F) (H : Data I D) (f : Unit → A → F) (G : Tr I → Triple A → F)
    (w : Receipt I A F) (X : Triple A) : Prop :=
  Adds (terms a D G X) (inserted a H (f ()) X) (w X)

omit [Fintype F] in
theorem bill_ok {a : Axes I A F} {H : Data I D} {f : Unit → A → F}
    {G : Tr I → Triple A → F} {X : Triple A}
    (h : Gate a H f G X) : Confirm a H f G (bill a D G) X := by
  unfold Confirm
  rw [h]
  exact trace_valid (terms a D G X)

theorem confirm_small (a : Axes I A F) (H : Data I D) (hn : 2 ≤ n)
    (hf : Fintype.card F ≤ n) (hj : Fintype.card (Tr I) ≤ n)
    (f : (B → Bool) → Unit → A → F) (G : (B → Bool) → Tr I → Triple A → F)
    (w : (B → Bool) → Receipt I A F)
    (fa : ∀ j x l, Symbol n (l+4) (fun m => f m j x))
    (ga : ∀ j x l, Symbol n (l+4) (fun m => G m j x))
    (wa : ∀ X i l, Symbol n (l+4) (fun m => w m X i)) (X : Triple A) :
    Formula.Small n (k+15) (fun m => Confirm a H (f m) (G m) (w m) X) := by
  exact small_trace (d := k) hn hf hj (fun j => Z D (a.three.coord j X))
    (fun j => ga j X _) (wa X)
    (operate hn hf (extend a H X)
      (fa () X.1 (k+1)) (fa () X.2.1 (k+1)) (fa () X.2.2 (k+1)))

end ShortClauses.ExactLine
