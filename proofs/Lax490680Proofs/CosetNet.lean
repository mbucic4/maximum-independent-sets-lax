/-
Straight-line computations on named wire addresses. The extension
invariant supports arbitrary fan-out via a single shared wire.
-/
import Lax490680Proofs.CosetBit
import Lax490680Proofs.CosetCertificate

namespace Lax490680Proofs

open Finset
noncomputable section
open scoped Classical
namespace MaximumTransversals.Scalar.Coset

variable {F B A : Type} [Field F]

namespace Rule

def boolean (F : Type) [Field F] : Rule F := ⟨0,-1,0,0,1,0⟩
def constant (F : Type) [Field F] (b : Bool) : Rule F := ⟨-bit F b,1,0,0,0,0⟩
def require (F : Type) [Field F] : Rule F := ⟨-1,0,1,0,0,0⟩

/-- Bilinear interpolation of a two-input truth table. -/
def operation (F : Type) [Field F] (op : Bool → Bool → Bool) : Rule F :=
  let a := bit F (op false false)
  let b := bit F (op true false)
  let c := bit F (op false true)
  let d := bit F (op true true)
  ⟨-a,1,a-b,a-c,0,b+c-a-d⟩

lemma boolean_iff (x y z : F) :
    (boolean F).eval x y z = 0 ↔ ∃ b : Bool, x = bit F b := by
  have he : (boolean F).eval x y z = x * (x-1) := by
    unfold eval boolean
    ring
  rw [he,mul_eq_zero,sub_eq_zero]
  simp [bit]

lemma constant_iff (x y z : F) (b : Bool) :
    (constant F b).eval x y z = 0 ↔ x = bit F b := by
  have he : (constant F b).eval x y z = x - bit F b := by
    unfold eval constant
    ring
  rw [he,sub_eq_zero]

lemma require_iff (x y z : F) :
    (require F).eval x y z = 0 ↔ y = 1 := by
  have he : (require F).eval x y z = y - 1 := by
    unfold eval require
    ring
  rw [he,sub_eq_zero]

lemma operation_iff (op : Bool → Bool → Bool) (x : F) (b c : Bool) :
    (operation F op).eval x (bit F b) (bit F c) = 0 ↔ x = bit F (op b c) := by
  have he : (operation F op).eval x (bit F b) (bit F c) = x - bit F (op b c) := by
    cases b <;> cases c <;> simp only [eval,operation,bit,Bool.false_eq_true,ite_true,ite_false] <;> ring
  rw [he,sub_eq_zero]

/-- Every pair of field inputs gives a legal output, even before
the Boolean interpretation of the predecessor wires is known. -/
lemma operation_exists (op : Bool → Bool → Bool) (y z : F) :
    ∃ x, (operation F op).eval x y z = 0 := by
  refine ⟨-((operation F op).eval 0 y z),?_⟩
  unfold eval operation
  ring

end Rule

structure Node (B F : Type) where
  y : B
  z : B
  test : Rule F

structure Plan (B F : Type) where
  used : Finset B
  row : B → Node B F
  closed : ∀ i ∈ used, (row i).y ∈ used ∧ (row i).z ∈ used

namespace Plan

def Model (P : Plan B F) (w : B → F) : Prop :=
  ∀ i ∈ P.used, (P.row i).test.eval (w i) (w (P.row i).y) (w (P.row i).z) = 0

def Stable (P Q : Plan B F) : Prop :=
  P.used ⊆ Q.used ∧ (∀ w, Q.Model w → P.Model w) ∧
    ∀ w, P.Model w → ∃ v, Q.Model v ∧ ∀ i ∈ P.used, v i = w i

namespace Stable

variable {P Q R : Plan B F}

lemma refl (P : Plan B F) : Stable P P :=
  ⟨Subset.rfl,fun _ h => h,fun w h => ⟨w,h,fun _ _ => rfl⟩⟩

lemma trans (h : Stable P Q) (g : Stable Q R) : Stable P R := by
  refine ⟨h.1.trans g.1,fun w e => h.2.1 w (g.2.1 w e),?_⟩
  intro w e
  obtain ⟨v,hv,ev⟩ := h.2.2 w e
  obtain ⟨u,hu,eu⟩ := g.2.2 v hv
  exact ⟨u,hu,fun i hi => (eu i (h.1 hi)).trans (ev i hi)⟩

end Stable

lemma Model.agree {P : Plan B F} {w v : B → F} (h : P.Model w)
    (e : ∀ i ∈ P.used, v i = w i) : P.Model v := by
  intro i hi
  obtain ⟨hy,hz⟩ := P.closed i hi
  rw [e i hi,e _ hy,e _ hz]
  exact h i hi

def insertRow (P : Plan B F) (i : B) (r : Node B F)
    (hy : r.y ∈ insert i P.used) (hz : r.z ∈ insert i P.used) : Plan B F where
  used := insert i P.used
  row := Function.update P.row i r
  closed := by
    intro j hj
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨hy,hz⟩
    · rw [Function.update_of_ne h]
      obtain ⟨hu,hv⟩ := P.closed j ((mem_insert.mp hj).resolve_left h)
      exact ⟨mem_insert_of_mem hu,mem_insert_of_mem hv⟩

lemma inserted_iff {P : Plan B F} {i : B} (hi : i ∉ P.used)
    {r : Node B F} {hy : r.y ∈ insert i P.used} {hz : r.z ∈ insert i P.used}
    (w : B → F) :
    (P.insertRow i r hy hz).Model w ↔
      P.Model w ∧ r.test.eval (w i) (w r.y) (w r.z) = 0 := by
  simp only [Model,insertRow,forall_mem_insert,Function.update_self]
  rw [and_comm]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have hn : j ≠ i := fun e => hi (e ▸ hj)
  rw [Function.update_of_ne hn]

lemma inserted_stable {P : Plan B F} {i : B} (hi : i ∉ P.used)
    {r : Node B F} {hy : r.y ∈ insert i P.used} {hz : r.z ∈ insert i P.used}
    (ok : ∀ w : B → F, ∃ t, r.test.eval t (Function.update w i t r.y)
      (Function.update w i t r.z) = 0) : Stable P (P.insertRow i r hy hz) := by
  refine ⟨subset_insert _ _,fun w hw => ((inserted_iff hi w).mp hw).1,?_⟩
  intro w hw
  obtain ⟨t,ht⟩ := ok w
  have e : ∀ j ∈ P.used, Function.update w i t j = w j := by
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  refine ⟨Function.update w i t,(inserted_iff hi _).mpr ⟨hw.agree e,?_⟩,e⟩
  rw [Function.update_self]
  exact ht

omit [Field F] in
lemma spare [Fintype B] (P : Plan B F) (h : P.used.card < Fintype.card B) :
    ∃ i, i ∉ P.used := by
  rw [← card_univ] at h
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i,hi⟩

lemma append_const [Fintype B] (P : Plan B F) (b : Bool)
    (h : P.used.card < Fintype.card B) :
    ∃ (Q : Plan B F) (i : B), Stable P Q ∧ Q.used.card = P.used.card + 1 ∧ i ∈ Q.used ∧
      ∀ w, Q.Model w → w i = bit F b := by
  obtain ⟨i,hi⟩ := P.spare h
  let r : Node B F := ⟨i,i,Rule.constant F b⟩
  have hm : i ∈ insert i P.used := mem_insert_self _ _
  refine ⟨P.insertRow i r hm hm,i,inserted_stable hi ?_,card_insert_of_notMem hi,hm,?_⟩
  · intro w
    exact ⟨bit F b,(Rule.constant_iff _ _ _ _).mpr rfl⟩
  · intro w hw
    exact (Rule.constant_iff _ _ _ _).mp ((inserted_iff hi w).mp hw).2

lemma append_gate [Fintype B] (P : Plan B F) (op : Bool → Bool → Bool)
    (h : P.used.card < Fintype.card B) {u v : B} (hu : u ∈ P.used) (hv : v ∈ P.used) :
    ∃ (Q : Plan B F) (i : B), Stable P Q ∧ Q.used.card = P.used.card + 1 ∧ i ∈ Q.used ∧
      ∀ w, Q.Model w → ∀ b c, w u = bit F b → w v = bit F c → w i = bit F (op b c) := by
  obtain ⟨i,hi⟩ := P.spare h
  let r : Node B F := ⟨u,v,Rule.operation F op⟩
  have hu' : u ∈ insert i P.used := mem_insert_of_mem hu
  have hv' : v ∈ insert i P.used := mem_insert_of_mem hv
  refine ⟨P.insertRow i r hu' hv',i,inserted_stable hi ?_,
    card_insert_of_notMem hi,mem_insert_self _ _,?_⟩
  · intro w
    have eu : u ≠ i := fun e => hi (e ▸ hu)
    have ev : v ≠ i := fun e => hi (e ▸ hv)
    obtain ⟨t,ht⟩ := Rule.operation_exists op (w u) (w v)
    refine ⟨t,?_⟩
    change (Rule.operation F op).eval t (Function.update w i t u) (Function.update w i t v) = 0
    rw [Function.update_of_ne eu,Function.update_of_ne ev]
    exact ht
  · intro w hw b c eb ec
    apply (Rule.operation_iff op _ b c).mp
    rw [← eb,← ec]
    exact ((inserted_iff hi w).mp hw).2

end Plan
end MaximumTransversals.Scalar.Coset
