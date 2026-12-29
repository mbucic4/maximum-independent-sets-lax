/-
Finite grids in a coordinate space, including products of three spaces.
The same interpolation lemmas work for a wire and for a gate coefficient.
-/
import Lax490680Proofs.CosetPoly
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Pi

namespace Lax490680Proofs

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {I J A B F : Type} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {m n : ℕ}

lemma sm_sum {U : Type} (s : Finset U) (p : U → F → F) (hp : ∀ i, Small n (p i)) :
    Small n (fun t => ∑ i ∈ s, p i t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (sm_const (0 : F) n)
  | @insert a s h ih =>
    simp only [sum_insert h]
    exact sm_add (hp a) ih

namespace OnLines
variable {a b : A → F}

lemma const (c : F) (n : ℕ) : OnLines n (fun _ : A => c) :=
  fun _ _ => sm_const c n

lemma lin (l : A →ₗ[F] F) : OnLines 1 (fun x => l x) := by
  intro x v
  simp only [map_add, map_smul, smul_eq_mul]
  exact sm_affine _ _

lemma le (ha : OnLines m a) (hm : m ≤ n) : OnLines n a :=
  fun x v => sm_le (ha x v) hm

lemma add (ha : OnLines n a) (hb : OnLines n b) :
    OnLines n (fun x => a x + b x) := fun x v => sm_add (ha x v) (hb x v)

lemma sub (ha : OnLines n a) (hb : OnLines n b) :
    OnLines n (fun x => a x - b x) := fun x v => sm_sub (ha x v) (hb x v)

lemma mul (ha : OnLines m a) (hb : OnLines n b) :
    OnLines (m+n) (fun x => a x * b x) := fun x v => sm_mul (ha x v) (hb x v)

lemma sum {U : Type} (s : Finset U) (p : U → A → F) (hp : ∀ i, OnLines n (p i)) :
    OnLines n (fun x => ∑ i ∈ s, p i x) := by
  intro x v
  exact sm_sum s (fun i t => p i (x+t • v)) (fun i => hp i x v)

lemma product {U : Type} (s : Finset U) (p : U → A → F) (hp : ∀ i, OnLines n (p i)) :
    OnLines (s.card * n) (fun x => ∏ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,card_empty,zero_mul] using (const (A:=A) (1 : F) 0)
  | @insert a s h ih =>
    simp only [prod_insert h,card_insert_of_notMem h,add_mul,one_mul]
    exact ((hp a).mul ih).le (by omega)

end OnLines

/-- A grid address is an assignment of elements of D to the coordinates. -/
abbrev Address (I : Type) {F : Type} (D : Finset F) := I → (D : Type)

def Z (D : Finset F) (t : F) : F := ∏ u ∈ D, (t-u)

def scale (D : Finset F) (c : F) : F := ∏ u ∈ D.erase c, (c-u)⁻¹

/-- One-coordinate Lagrange basis polynomial. -/
def pick (D : Finset F) (c x : F) : F := (∏ u ∈ D.erase c, (x-u)) * scale D c

lemma Z_mem {D : Finset F} {c : F} (hc : c ∈ D) : Z D c = 0 :=
  prod_eq_zero hc (sub_self c)

lemma pick_factor {D : Finset F} {c : F} (hc : c ∈ D) (x : F) :
    pick D c x * (x-c) = Z D x * scale D c := by
  unfold pick Z
  rw [← mul_prod_erase D _ hc]
  ring

lemma pick_eval {D : Finset F} (a b : (D : Type)) :
    pick D a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    rw [if_pos rfl]
    unfold pick scale
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro x hx
    have hn : (a : F) ≠ x := (mem_erase.mp hx).1.symm
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hn)
  · rw [if_neg h]
    have hn : (b : F) ≠ (a : F) := fun h' => h (Subtype.ext h'.symm)
    have h0 := pick_factor a.property (b : F)
    rw [Z_mem b.property, zero_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hn)

lemma Z_lines (D : Finset F) (l : A →ₗ[F] F) :
    OnLines D.card (fun x => Z D (l x)) := by
  have h := OnLines.product D (fun u x => l x - u)
    (fun u => (OnLines.lin l).sub (OnLines.const u 1))
  rw [mul_one] at h
  exact h

lemma pick_lines {D : Finset F} (c : (D : Type)) (l : A →ₗ[F] F) :
    OnLines (D.card - 1) (fun x => pick D c (l x)) := by
  have h := OnLines.product (D.erase c) (fun u x => l x - u)
    (fun u => (OnLines.lin l).sub (OnLines.const u 1))
  rw [card_erase_of_mem c.property, mul_one] at h
  exact (h.mul (OnLines.const (scale D c) 0)).le (by omega)

/-- Linear coordinate functions and their grid. -/
structure Axes (I A F : Type) [Field F] [AddCommGroup A] [Module F A] where
  coord : I → A →ₗ[F] F
  pack : (I → F) → A
  read_pack : ∀ (c : I → F) (i : I), coord i (pack c) = c i

namespace Axes

def standard (I F : Type) [Field F] : Axes I (I → F) F where
  coord := fun i => LinearMap.proj i
  pack := id
  read_pack := fun _ _ => rfl

def pair (a : Axes I A F) (b : Axes J B F) : Axes (I ⊕ J) (A × B) F where
  coord := Sum.elim (fun i => (a.coord i).comp (LinearMap.fst F A B))
    (fun j => (b.coord j).comp (LinearMap.snd F A B))
  pack := fun c => (a.pack (c ∘ Sum.inl), b.pack (c ∘ Sum.inr))
  read_pack := by
    intro c i
    cases i with
    | inl i => exact a.read_pack (c ∘ Sum.inl) i
    | inr j => exact b.read_pack (c ∘ Sum.inr) j

def three (a : Axes I A F) : Axes (I ⊕ I ⊕ I) (Triple A) F := a.pair (a.pair a)

variable (a : Axes I A F)

variable {D : Finset F}

def point (c : Address I D) : A := a.pack (fun i => (c i).val)

lemma read (c : Address I D) (i : I) : a.coord i (a.point c) = c i :=
  a.read_pack _ _

variable [Fintype I]

def basis (c : Address I D) (x : A) : F := ∏ i, pick D (c i) (a.coord i x)

lemma basis_line (c : Address I D) :
    OnLines (Fintype.card I * (D.card - 1)) (a.basis c) := by
  have h := OnLines.product univ (fun i x => pick D (c i) (a.coord i x))
    (fun i => pick_lines (c i) (a.coord i))
  rw [card_univ] at h
  exact h

lemma basis_read (b c : Address I D) :
    a.basis b (a.point c) = if b = c then 1 else 0 := by
  simp only [basis,read,pick_eval]
  by_cases h : b = c
  · subst b
    simp
  · rw [if_neg h]
    have hn : ∃ i, b i ≠ c i := by
      by_contra hl
      apply h
      funext i
      exact of_not_not (fun hi => hl ⟨i,hi⟩)
    obtain ⟨i,hi⟩ := hn
    exact prod_eq_zero (mem_univ i) (if_neg hi)

def interpolate (w : Address I D → F) (x : A) : F := ∑ b, a.basis b x * w b

theorem interpolate_line (w : Address I D → F) :
    OnLines (Fintype.card I * (D.card - 1)) (a.interpolate w) := by
  apply OnLines.sum univ (fun b x => a.basis b x * w b)
  intro b
  exact ((a.basis_line b).mul (OnLines.const (w b) 0)).le (by omega)

theorem interpolate_read (w : Address I D → F) (c : Address I D) :
    a.interpolate w (a.point c) = w c := by
  simp [interpolate, basis_read]

end Axes

end MaximumTransversals.Scalar.Coset
