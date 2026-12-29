/-
One computation shared by a family of circuits. All gate equations are
fixed in every predicate. Only the requested output changes. No error
correcting code for the input word is needed.
-/
import Lax490680Proofs.CosetCircuit

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A B C I : Type} [Field F] {D : Finset F} {S : ℕ}

private theorem network [Fintype B] {p : C → (A → Bool) → Bool}
    (circuit : ∀ c, Lax490680.Coding.Circuit A (p c) S)
    (P : Plan B F) (e : A → B) (he : ∀ i, e i ∈ P.used)
    (T : Finset C) (room : T.card*S + P.used.card ≤ Fintype.card B) :
    ∃ Q : Plan B F, P.Stable Q ∧ Q.used.card ≤ P.used.card+T.card*S ∧
      ∀ c ∈ T, ∃ o ∈ Q.used, ∀ w, Q.Model w → ∀ x : A → Bool,
        (∀ i, w (e i) = bit F (x i)) → w o = bit F (p c x) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨P,Plan.Stable.refl _,by simp,by simp⟩
  | @insert c T h ih =>
    rw [card_insert_of_notMem h,Nat.succ_mul] at room ⊢
    obtain ⟨Q,hq,count,ok⟩ := ih (by omega)
    obtain ⟨R,o,hr,cap,live,out⟩ :=
      Plan.compile (circuit c) Q e (fun i => hq.1 (he i)) (by omega)
    refine ⟨R,hq.trans hr,by omega,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|a
    · exact ⟨o,live,out⟩
    · obtain ⟨j,hj,hj'⟩ := ok z a
      exact ⟨j,hr.1 hj,fun w hw => hj' w (hr.2.1 w hw)⟩

/-- Assigning all wires at once proves honest acceptance for every
true output. Conversely, for any wire assignment one common input
explains all outputs whose equations hold. -/
theorem wire_grid [Fintype A] [Fintype C] [Fintype I] {p : C → (A → Bool) → Bool}
    (circuit : ∀ c, Lax490680.Coding.Circuit A (p c) S)
    (room : Fintype.card C*S + Fintype.card A + 1 ≤ Fintype.card (Address I D)) :
    ∃ H : C → Data I D,
      (∀ x, ∃ w, ∀ c, p c x = true → Satisfies (H c) w) ∧
      (∀ w, ∃ x, ∀ c, Satisfies (H c) w → p c x = true) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Address I D) by omega)
  let P := Plan.inputs F e
  have count : P.used.card = Fintype.card A := by simp [P,Plan.inputs]
  obtain ⟨Q,stable,space,good⟩ := network circuit P e (Plan.inputs_mem e) univ
    (by rw [card_univ]; omega)
  rw [card_univ] at space
  obtain ⟨u,free⟩ := Q.spare (by omega)
  choose out live value using fun c => good c (mem_univ _)
  choose R equation using fun c => Plan.append_require (live c) free
  let H : C → Data I D := fun c => (R c).grid
  have link (w : Address I D → F) (c : C) :
      Satisfies (H c) w ↔ Q.Model w ∧ w (out c) = 1 :=
    (Plan.grid_iff _ _).trans (equation c w)
  refine ⟨H,?_,?_⟩
  · intro x
    let v := Function.extend e (fun i => bit F (x i)) (fun _ => 0)
    have hv : ∀ i, v (e i) = bit F (x i) := e.injective.extend_apply _ _
    obtain ⟨w,hw,ew⟩ := stable.2.2 v ((Plan.inputs_iff e v).mpr ⟨x,hv⟩)
    have bits : ∀ i, w (e i) = bit F (x i) :=
      fun i => (ew _ (Plan.inputs_mem e i)).trans (hv i)
    refine ⟨w,fun c yes => (link w c).mpr ⟨hw,?_⟩⟩
    rw [value c w hw x bits,yes]
    rfl
  · intro w
    by_cases valid : Q.Model w
    · obtain ⟨x,bits⟩ := (Plan.inputs_iff e w).mp (stable.2.1 w valid)
      refine ⟨x,fun c pass => bit_injective F ?_⟩
      rw [← value c w valid x bits,((link w c).mp pass).2]
      rfl
    · exact ⟨fun _ => false, fun c pass => (valid ((link w c).mp pass).1).elim⟩

end ShortClauses.ExactLine
