/-
Actual shuffles of the sites or atoms of one unit. A permutation
preserves list names, and a fixed set of marked positions pulls back
to the discarded objects. The same shuffle works for all records.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Sum

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.Shuffles

variable {A J Z Y : Type*}

/-- The permutation group of the partition into named lists. -/
def group (name : A → J) : Subgroup (Equiv.Perm A) where
  carrier := {π | ∀ a, name (π a) = name a}
  one_mem' _ := rfl
  mul_mem' {π τ} hp ht a := (hp (τ a)).trans (ht a)
  inv_mem' {π} hp a := by
    change name (π.symm a) = name a
    simpa using (hp (π.symm a)).symm

/-- One shuffle is exactly a tuple of unrestricted permutations, one
per list. Thus the uniform law agrees with independent list shuffles. -/
def byList (name : A → J) :
    group name ≃ ((j : J) → Equiv.Perm {x // name x = j}) where
  toFun π j := π.val.subtypePerm (p := fun x => name x = j)
    (fun x => by rw [π.property x])
  invFun f := ⟨(Equiv.sigmaFiberEquiv name).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv name)),
    fun a => (f (name a) ⟨a,rfl⟩).property⟩
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv f := by
    funext j
    apply Equiv.ext
    rintro ⟨a,rfl⟩
    rfl

variable [DecidableEq A] [Fintype A] [DecidableEq J] (name : A → J)

instance finiteGroup : Fintype (group name) :=
  Fintype.subtype (univ.filter fun π : Equiv.Perm A => ∀ a, name (π a) = name a)
    (fun π => by rw [mem_filter,and_iff_right (mem_univ _)]; rfl)

def fibre (j : J) : Finset A := univ.filter (fun a => name a = j)

def discard (M : Finset A) (π : group name) : Finset A :=
  univ.filter fun a => π.val a ∈ M

omit [Fintype A] [DecidableEq J] in
def exchange (a b : A) (same : name b = name a) : group name := by
  refine ⟨Equiv.swap a b,?_⟩
  intro x
  by_cases ha : x = a
  · rw [ha,Equiv.swap_apply_left,same]
  by_cases hb : x = b
  · rw [hb,Equiv.swap_apply_right,same]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

variable [DecidableEq Z]

end MaximumTransversals.Shuffles
