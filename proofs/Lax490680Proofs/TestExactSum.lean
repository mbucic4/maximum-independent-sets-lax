/-
Short addition traces. A sum of at most n contributions costs
polynomial size even if the addition table is given as a truth table.
Every prefix, including the two endpoints, is explicitly checked.
-/
import Lax490680Proofs.TestExactEntry

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine

variable {F A J : Type} [Field F] [Fintype F] [Fintype J] {n d : ℕ}

abbrev Steps (J : Type) [Fintype J] := Fin (Fintype.card J + 1)

def trace (u : J → F) (i : Steps J) : F :=
  ∑ j ∈ univ.filter (fun j => (Fintype.equivFin J j).val < i.val), u j

def Adds (u : J → F) (z : F) (w : Steps J → F) : Prop :=
  w 0 = 0 ∧ w (Fin.last _) = z ∧ ∀ i : Fin (Fintype.card J),
    w i.succ = w i.castSucc + u ((Fintype.equivFin J).symm i)

omit [Fintype F] in
theorem trace_valid (u : J → F) : Adds u (∑ j, u j) (trace u) := by
  refine ⟨by simp [trace],?_,?_⟩
  · have eq : univ.filter (fun j => (Fintype.equivFin J j).val < Fintype.card J) =
        univ := filter_true_of_mem (fun j _ => (Fintype.equivFin J j).isLt)
    simp only [trace,Fin.val_last,eq]
  · intro i
    let e := Fintype.equivFin J
    have eq : univ.filter (fun j => (e j).val < i.succ.val) =
        insert (e.symm i) (univ.filter (fun j => (e j).val < i.castSucc.val)) := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert,← Equiv.apply_eq_iff_eq e,
        Equiv.apply_symm_apply,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    change (∑ j ∈ univ.filter (fun j => (e j).val < i.succ.val), u j) =
      (∑ j ∈ univ.filter (fun j => (e j).val < i.castSucc.val), u j) + u (e.symm i)
    rw [eq,sum_insert (by simp),add_comm]

omit [Fintype F] in
theorem Adds.result {u : J → F} {z : F} {w : Steps J → F} (h : Adds u z w) :
    z = ∑ j, u j := by
  have t := trace_valid u
  have eq (i : Steps J) : w i = trace u i := by
    induction i using Fin.induction with
    | zero => exact h.1.trans t.1.symm
    | succ i ih => rw [h.2.2 i,t.2.2 i,ih]
  exact h.2.1.symm.trans ((eq _).trans t.2.1)

open Formula

theorem small_trace (hn : 2 ≤ n) (hf : Fintype.card F ≤ n) (hj : Fintype.card J ≤ n)
    (k : J → F) {v : J → (A → Bool) → F} {w : Steps J → (A → Bool) → F}
    {z : (A → Bool) → F}
    (sv : ∀ i, Symbol n (d+4) (v i))
    (sw : ∀ i l, Symbol n (l+4) (w i))
    (sz : Symbol n (d+11) z) :
    Small n (d+15) (fun m => Adds (fun i => k i * v i m) (z m) (fun i => w i m)) := by
  apply pair hn And
  · exact sw 0 (d+10) 0
  · apply pair hn And
    · exact agree hn hf (sw _ (d+7)) sz
    · apply Formula.all hn (show Fintype.card (Fin (Fintype.card J)) ≤ n by rw [Fintype.card_fin]; exact hj)
      intro i
      exact agree hn hf (sw _ (d+6))
        (operate hn hf (fun a b _ => a + k ((Fintype.equivFin J).symm i) * b)
          (sw _ d) (sv _) (sv ((Fintype.equivFin J).symm i)))

end ShortClauses.ExactLine
