/-
A degree-preserving finite-grid quotient certificate without multivariate
division. The proof factors a single coordinate in each basis term.
-/
import Lax490680Proofs.CosetAxes

namespace Lax490680Proofs

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F A B I J : Type} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] {m n : ℕ}

variable [Fintype I] {D : Finset F} {a : Axes I A F} {U V : A → F}

/-- The degree parameter bounds the quotients, before multiplication by Z. -/
def Split (D : Finset F) (a : Axes I A F) (n : ℕ) (U : A → F) : Prop :=
  ∃ g : I → A → F, (∀ i, OnLines n (g i)) ∧
    ∀ x, U x = ∑ i, Z D (a.coord i x) * g i x

namespace Split

lemma le (h : Split D a m U) (hm : m ≤ n) : Split D a n U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g,fun i => (hg i).le hm,e⟩

lemma zero (D : Finset F) (a : Axes I A F) (n : ℕ) : Split D a n (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => OnLines.const 0 n, fun _ => by simp⟩

lemma add (hu : Split D a n U) (hv : Split D a n V) : Split D a n (fun x => U x + V x) := by
  obtain ⟨g,hg,eg⟩ := hu
  obtain ⟨f,hf,ef⟩ := hv
  refine ⟨fun i x => g i x + f i x,fun i => (hg i).add (hf i),?_⟩
  intro x
  simp only [eg,ef,mul_add,sum_add_distrib]

lemma sub (hu : Split D a n U) (hv : Split D a n V) : Split D a n (fun x => U x - V x) := by
  obtain ⟨g,hg,eg⟩ := hu
  obtain ⟨f,hf,ef⟩ := hv
  refine ⟨fun i x => g i x - f i x,fun i => (hg i).sub (hf i),?_⟩
  intro x
  simp only [eg,ef,mul_sub,sum_sub_distrib]

lemma mul (hu : Split D a m U) (hv : OnLines n V) :
    Split D a (m+n) (fun x => U x * V x) := by
  obtain ⟨g,hg,eg⟩ := hu
  refine ⟨fun i x => g i x * V x,fun i => (hg i).mul hv,?_⟩
  intro x
  simp only [eg,sum_mul,mul_assoc]

lemma sum {T : Type} (s : Finset T) (p : T → A → F) (hp : ∀ i, Split D a n (p i)) :
    Split D a n (fun x => ∑ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero D a n)
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (hp i).add ih

lemma single (a : Axes I A F) (j : I) (hv : OnLines n V) :
    Split D a n (fun x => Z D (a.coord j x) * V x) := by
  refine ⟨fun i => if i = j then V else fun _ => 0, ?_, ?_⟩
  · intro i
    by_cases h : i = j
    · simpa only [if_pos h] using hv
    · simpa only [if_neg h] using OnLines.const (A:=A) (0:F) n
  · intro x
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp
    · intro i _ h
      simp [h]

end Split

/-- U of degree n has the prescribed expansion after subtracting its
value at a grid point c and multiplying by that point's basis monomial. -/
structure Fits (a : Axes I A F) (c : Address I D) (n : ℕ) (U : A → F) : Prop where
  degree : OnLines n U
  quot : Split D a (Fintype.card I * (D.card - 1) - D.card + n)
    (fun x => a.basis c x * (U x - U (a.point c)))

namespace Fits
variable {c : Address I D}

lemma le (hu : Fits a c m U) (hm : m ≤ n) : Fits a c n U :=
  ⟨hu.degree.le hm,hu.quot.le (Nat.add_le_add_left hm _)⟩

lemma const (u : F) (n : ℕ) : Fits a c n (fun _ => u) := by
  refine ⟨OnLines.const _ _,?_⟩
  simp only [sub_self,mul_zero]
  exact Split.zero _ _ _

lemma add (hu : Fits a c n U) (hv : Fits a c n V) :
    Fits a c n (fun x => U x + V x) := by
  refine ⟨hu.degree.add hv.degree,?_⟩
  have he : (fun x => a.basis c x * ((U x + V x) - (U (a.point c) + V (a.point c)))) =
      (fun x => a.basis c x * (U x - U (a.point c)) + a.basis c x * (V x - V (a.point c))) := by
    funext x
    ring
  rw [he]
  exact hu.quot.add hv.quot

lemma sub (hu : Fits a c n U) (hv : Fits a c n V) :
    Fits a c n (fun x => U x - V x) := by
  refine ⟨hu.degree.sub hv.degree,?_⟩
  have he : (fun x => a.basis c x * ((U x - V x) - (U (a.point c) - V (a.point c)))) =
      (fun x => a.basis c x * (U x - U (a.point c)) - a.basis c x * (V x - V (a.point c))) := by
    funext x
    ring
  rw [he]
  exact hu.quot.sub hv.quot

lemma mul (hu : Fits a c m U) (hv : Fits a c n V) :
    Fits a c (m+n) (fun x => U x * V x) := by
  refine ⟨hu.degree.mul hv.degree,?_⟩
  have he : (fun x => a.basis c x * (U x * V x - U (a.point c) * V (a.point c))) =
      (fun x => a.basis c x * (U x - U (a.point c)) * V x +
                a.basis c x * (V x - V (a.point c)) * U (a.point c)) := by
    funext x
    ring
  rw [he]
  exact ((hu.quot.mul hv.degree).le (by omega)).add
    ((hv.quot.mul (OnLines.const (U (a.point c)) 0)).le (by omega))

lemma sum {T : Type} (s : Finset T) (p : T → A → F) (hp : ∀ i, Fits a c n (p i)) :
    Fits a c n (fun x => ∑ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (a:=a) (c:=c) 0 n)
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (hp i).add ih

lemma product {T : Type} (s : Finset T) (p : T → A → F) (hp : ∀ i, Fits a c n (p i)) :
    Fits a c (s.card * n) (fun x => ∏ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,card_empty,zero_mul] using (const (a:=a) (c:=c) 1 0)
  | @insert i s h ih =>
    simp only [prod_insert h,card_insert_of_notMem h,add_mul,one_mul]
    exact ((hp i).mul ih).le (by omega)

/-- Pull out factor j from the basis. It pairs with the coordinate
difference to give a scalar multiple of Z. -/
lemma coord (a : Axes I A F) (c : Address I D) (j : I) :
    Fits a c 1 (fun x => a.coord j x) := by
  refine ⟨OnLines.lin _,?_⟩
  let rest := fun x => ∏ i ∈ univ.erase j, pick D (c i) (a.coord i x)
  have hr : OnLines ((Fintype.card I - 1) * (D.card - 1)) rest := by
    have h := OnLines.product (univ.erase j) (fun i x => pick D (c i) (a.coord i x))
      (fun i => pick_lines (c i) (a.coord i))
    rw [card_erase_of_mem (mem_univ j), card_univ] at h
    exact h
  have he : (fun x => a.basis c x * (a.coord j x - a.coord j (a.point c))) =
      (fun x => Z D (a.coord j x) * (rest x * scale D (c j))) := by
    funext x
    rw [a.read]
    unfold Axes.basis
    rw [← mul_prod_erase univ _ (mem_univ j)]
    change pick D (c j) (a.coord j x) * rest x * (a.coord j x - (c j).val) = _
    rw [mul_right_comm, pick_factor (c j).property]
    ring
  rw [he]
  apply (Split.single a j (hr.mul (OnLines.const (scale D (c j)) 0))).le
  rw [Nat.sub_mul, Nat.one_mul]
  omega

lemma pick_coord (a : Axes I A F) (c : Address I D) (j : I) (b : (D : Type)) :
    Fits a c (D.card-1) (fun x => pick D b (a.coord j x)) := by
  have h := product (D.erase b) (fun u x => a.coord j x - u)
    (fun u => (coord a c j).sub (const u 1))
  rw [card_erase_of_mem b.property,mul_one] at h
  exact (h.mul (const (scale D b) 0)).le (by omega)

/-- A wire table read on one component of the larger address. -/
lemma interpolate [Fintype J] (b : Axes J B F) (w : Address J D → F) (p : A → B)
    (hp : ∀ j, ∃ i, ∀ x, b.coord j (p x) = a.coord i x) :
    Fits a c (Fintype.card J * (D.card-1)) (fun x => b.interpolate w (p x)) := by
  apply sum univ (fun d x => b.basis d (p x) * w d)
  intro d
  have h : Fits a c (Fintype.card J * (D.card-1)) (fun x => b.basis d (p x)) := by
    rw [← card_univ]
    apply product univ (fun j x => pick D (d j) (b.coord j (p x)))
    intro j
    obtain ⟨i,hi⟩ := hp j
    simp only [hi]
    exact pick_coord a c i (d j)
  exact (h.mul (const (w d) 0)).le (by omega)

end Fits

end MaximumTransversals.Scalar.Coset
