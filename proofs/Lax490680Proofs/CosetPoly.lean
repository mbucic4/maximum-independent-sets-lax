/-
Low-degree restrictions of scalar gates and their zero test.
A gate has a constant, three linear terms, an input square and a
predecessor product. The coefficients need not be constant on lines.
-/
import Lax490680Proofs.CosetCount
import Mathlib.Algebra.Polynomial.Roots

namespace Lax490680Proofs

open Finset Polynomial
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F : Type} [Field F] {h k m n : ℕ} {a b : F → F}

lemma sm_le (ha : Small m a) (hm : m ≤ n) : Small n a := by
  obtain ⟨p,hp,e⟩ := ha
  exact ⟨p,hp.trans hm,e⟩

lemma sm_add (ha : Small n a) (hb : Small n b) :
    Small n (fun t => a t + b t) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  exact ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq),
    fun t => by rw [eval_add,ep,eq]⟩

lemma sm_sub (ha : Small n a) (hb : Small n b) :
    Small n (fun t => a t - b t) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  exact ⟨p-q, (natDegree_sub_le _ _).trans (max_le hp hq),
    fun t => by rw [eval_sub,ep,eq]⟩

lemma sm_mul (ha : Small m a) (hb : Small n b) :
    Small (m+n) (fun t => a t * b t) := by
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hb
  exact ⟨p*q, natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun t => by rw [eval_mul,ep,eq]⟩

lemma sm_const (c : F) (n : ℕ) : Small n (fun _ : F => c) :=
  ⟨C c, by rw [natDegree_C]; exact Nat.zero_le _, fun _ => eval_C⟩

lemma sm_affine (a b : F) : Small 1 (fun t : F => a + t*b) := by
  refine ⟨C a + X*C b, ?_, ?_⟩
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  · intro t
    rw [eval_add, eval_mul, eval_C, eval_C, eval_X]

/-- A polynomial of degree ≤ half the field size vanishing at a strict
majority of points vanishes identically. -/
lemma sm_zero [Fintype F] (ha : Small n a) (hn : 2*n ≤ Fintype.card F)
    (p : F → Prop) (hmiss : 2 * miss p < Fintype.card F)
    (he : ∀ t, p t → a t = 0) : a 0 = 0 := by
  obtain ⟨g,hg,eg⟩ := ha
  by_cases hz : g = 0
  · rw [← eg, hz, eval_zero]
  have hsub : univ.filter p ⊆ g.roots.toFinset := by
    intro t ht
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hz).mpr
    exact (eg t).trans (he t (mem_filter.mp ht).2)
  have hc := (card_le_card hsub).trans (g.roots.toFinset_card_le.trans (card_roots' g))
  have hs : (univ.filter p).card + miss p = Fintype.card F :=
    (card_filter_add_card_filter_not p).trans card_univ
  omega

variable {A : Type} [AddCommGroup A] [Module F A]

abbrev Triple (A : Type) := A × A × A

/-- A coefficient field has bounded degree on every parametrized line. -/
def OnLines (k : ℕ) (c : A → F) : Prop :=
  ∀ x v : A, Small k (fun t : F => c (x + t • v))

/-- The gate after replacing each wire by a low-degree univariate. -/
def Restricted (k h : ℕ) (H : A → F → F → F → F) : Prop :=
  ∀ (X V : A) (f g l : F → F), Small h f → Small h g → Small h l →
    Small (k+2*h) (fun t => H (X+t • V) (f t) (g t) (l t))

def gate (c₀ c₁ c₂ c₃ c₄ c₅ : A → F) (X : A) (x y z : F) : F :=
  c₀ X + c₁ X * x + c₂ X * y + c₃ X * z + c₄ X * x * x + c₅ X * y * z

end MaximumTransversals.Scalar.Coset
