/-
Compile Lax490680.Coding.Circuit to one grid rule per newly allocated wire.
The total cost bound includes the input rows and the output requirement.
-/
import Lax490680Proofs.CosetNet
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lax490680.Coding

namespace Lax490680Proofs

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F I A B : Type} [Field F] {D : Finset F}

namespace Plan

/-- Extending an already computed prefix gives the share constructor
a reusable output address. Inputs may alias, as needed by renaming. -/
theorem compile [Fintype B] {p : (A → Bool) → Bool} {n : ℕ}
    (h : Lax490680.Coding.Circuit A p n) (P : Plan B F) (e : A → B)
    (he : ∀ i, e i ∈ P.used) (room : n + P.used.card ≤ Fintype.card B) :
    ∃ (Q : Plan B F) (o : B), Stable P Q ∧ Q.used.card ≤ P.used.card+n ∧ o ∈ Q.used ∧
      ∀ w, Q.Model w → ∀ x : A → Bool, (∀ i, w (e i) = bit F (x i)) → w o = bit F (p x) := by
  induction h generalizing P with
  | input i =>
    exact ⟨P,e i,Stable.refl _,by omega,he i,fun _ _ _ h => h i⟩
  | const b =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := P.append_const b (by omega)
    exact ⟨Q,o,hq,cq.le,ho,fun w hw _ _ => ok w hw⟩
  | gate op _ _ il ir =>
    obtain ⟨Q,u,hq,cq,hu,ok₁⟩ := il P e he (by omega)
    obtain ⟨R,v,hr,cr,hv,ok₂⟩ := ir Q e (fun i => hq.1 (he i)) (by omega)
    obtain ⟨S,o,hs,cs,ho,ok⟩ := R.append_gate op (by omega) (hr.1 hu) hv
    refine ⟨S,o,(hq.trans hr).trans hs,by omega,ho,?_⟩
    intro w hw x hx
    have wr := hs.2.1 w hw
    exact ok w hw _ _ (ok₁ w (hr.2.1 w wr) x hx) (ok₂ w wr x hx)
  | rename f _ ih =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := ih P (fun i => e (f i)) (fun i => he (f i)) room
    exact ⟨Q,o,hq,cq,ho,fun w hw x hx => ok w hw (fun i => x (f i)) (fun i => hx (f i))⟩
  | @share A f g m n _ _ ia ib =>
    obtain ⟨Q,u,hq,cq,hu,ok₁⟩ := ia P e he (by omega)
    let e' := fun i : Option A => Option.elim i u e
    have he' : ∀ i, e' i ∈ Q.used := by
      rintro (_|i)
      · exact hu
      · exact hq.1 (he i)
    obtain ⟨R,o,hr,cr,ho,ok₂⟩ := ib Q e' he' (by omega)
    refine ⟨R,o,hq.trans hr,by omega,ho,?_⟩
    intro w hw x hx
    apply ok₂ w hw (fun i => Option.elim i (f x) x)
    rintro (_|i)
    · exact ok₁ w (hr.2.1 w hw) x hx
    · exact hx i
  | weaken _ _ ih =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := ih P e he (by omega)
    exact ⟨Q,o,hq,by omega,ho,ok⟩

def inputs (F : Type) [Field F] [Fintype A] (e : A ↪ B) : Plan B F where
  used := univ.map e
  row := fun i => ⟨i,i,Rule.boolean F⟩
  closed := fun _ h => ⟨h,h⟩

lemma inputs_mem [Fintype A] (e : A ↪ B) (i : A) : e i ∈ (inputs F e).used :=
  mem_map.mpr ⟨i,mem_univ _,rfl⟩

lemma inputs_iff [Fintype A] (e : A ↪ B) (w : B → F) :
    (inputs F e).Model w ↔ ∃ x : A → Bool, ∀ i, w (e i) = bit F (x i) := by
  constructor
  · intro h
    have hh : ∀ i, ∃ b, w (e i) = bit F b :=
      fun i => (Rule.boolean_iff _ _ _).mp (h _ (inputs_mem e i))
    exact ⟨fun i => (hh i).choose,fun i => (hh i).choose_spec⟩
  · rintro ⟨x,hx⟩ j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact (Rule.boolean_iff _ _ _).mpr ⟨x i,hx i⟩

/-- At just one triple per active row supply that row's equation.
Every other triple carries the zero polynomial. -/
def grid (P : Plan (Address I D) F) : Data I D :=
  fun c => let i := first c
           if i ∈ P.used ∧ second c = (P.row i).y ∧ third c = (P.row i).z then
             (P.row i).test
           else ⟨0,0,0,0,0,0⟩

lemma grid_iff (P : Plan (Address I D) F) (w : Address I D → F) :
    Satisfies P.grid w ↔ P.Model w := by
  constructor
  · intro h i hi
    let c : Address (Tr I) D := Sum.elim i (Sum.elim (P.row i).y (P.row i).z)
    have h₀ : i ∈ P.used ∧ second c = (P.row i).y ∧ third c = (P.row i).z := ⟨hi,rfl,rfl⟩
    have he := h c
    simp only [grid, show first c = i from rfl, if_pos h₀] at he
    exact he
  · intro h c
    simp only [grid]
    split
    · rename_i h'
      rw [h'.2.1,h'.2.2]
      exact h _ h'.1
    · simp [Rule.eval]

lemma append_require {P : Plan B F} {o u : B} (ho : o ∈ P.used) (hu : u ∉ P.used) :
    ∃ Q : Plan B F, ∀ w, Q.Model w ↔ P.Model w ∧ w o = 1 := by
  let t : Node B F := ⟨o,o,Rule.require F⟩
  have ho' : o ∈ insert u P.used := mem_insert_of_mem ho
  refine ⟨P.insertRow u t ho' ho',?_⟩
  intro w
  exact (inserted_iff hu w).trans (and_congr_right (fun _ => Rule.require_iff _ _ _))

end Plan

end MaximumTransversals.Scalar.Coset
