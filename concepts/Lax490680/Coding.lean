import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
---
title: Three-literal tests with a common decoding
type: lemma
---
Each output tests a Boolean circuit of size at most $S$ on the same input.
A record specifies the active outputs. Every record has an input passing
all inactive outputs, and every input has a record whose active outputs
all reject it. These two properties persist with a polynomial table and
weighted three-literal clauses. The decoding is common to all outputs,
and an active output rejects at least a $(\lfloor\log_2 S\rfloor+2)^{-451}$
fraction of its clause weight.
-/

namespace Lax490680.Coding
open Finset
open scoped Classical

inductive Circuit : (A : Type) → ((A → Bool) → Bool) → ℕ → Prop where
  | input {A} (i : A) : Circuit A (fun x => x i) 1
  | const {A} (b : Bool) : Circuit A (fun _ => b) 1
  | gate {A f g m n} (op : Bool → Bool → Bool) (left : Circuit A f m)
      (right : Circuit A g n) : Circuit A (fun x => op (f x) (g x)) (m+n+1)
  | rename {A B f n} (e : A → B) (h : Circuit A f n) :
      Circuit B (fun x => f (fun a => x (e a))) n
  | share {A f g m n} (aux : Circuit A f m) (body : Circuit (Option A) g n) :
      Circuit A (fun x => g (fun i => Option.elim i (f x) x)) (m+n)
  | weaken {A f m n} (h : Circuit A f m) (bound : m ≤ n) : Circuit A f n

def Testable (C R : Type) (active : R → C → Prop) (S : ℕ) : Prop :=
  ∃ l : ℕ, 1 ≤ l ∧ l ≤ S ∧ ∃ pred : C → (Fin l → Bool) → Bool,
    (∀ c, Circuit (Fin l) (pred c) S) ∧
    (∀ w : R, ∃ x, ∀ c, ¬active w c → pred c x = true) ∧
    (∀ x, ∃ w : R, ∀ c, active w c → pred c x ≠ true)

abbrev Clause (B : Type) := Fin 3 → B × Bool

def Holds {B : Type} (m : B → Bool) (q : Clause B) : Prop :=
  ∃ j, m (q j).1 = (q j).2

structure Check (C R : Type) (active : R → C → Prop) (Q limit : ℕ) where
  B : Type
  I : Type
  [fiB : Fintype B]
  [fiI : Fintype I]
  bits : Fintype.card B ≤ limit
  count : Fintype.card I ≤ limit
  record : (B → Bool) → R
  μ : C → I → ℝ
  q : C → I → Clause B
  mass : ∀ c, ∑ i, μ c i = 1
  pos : ∀ c i, 0 ≤ μ c i
  honest : ∀ w, ∃ m : B → Bool, ∀ c, ¬active w c → ∀ i, 0 < μ c i → Holds m (q c i)
  reject : ∀ m c, active (record m) c →
    1 / (Q : ℝ) ≤ ∑ i ∈ univ.filter (fun i => ¬Holds m (q c i)), μ c i

axiom common {C R : Type} [Fintype C] {active : R → C → Prop} {S : ℕ}
    (hs : 2 ≤ S) (hc : Fintype.card C ≤ S) (input : Testable C R active S) :
    Nonempty (Check C R active ((Nat.log 2 S + 2)^451) (S^2890))

end Lax490680.Coding
