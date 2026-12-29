/-
One uniform set of 4n+1 clause occurrences per tape. Identity gates
pad shorter lists. A private filling exists for every accepting
input, and satisfying all occurrences forces acceptance.
-/
import Lax490680Proofs.TestExactWire

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.Wiring
open Frequencies MaximumTransversals.Proximity

variable {A B : Type} {n : ℕ}

abbrev Index (n : ℕ) := Option (Fin n × Bool × Bool)

theorem index_size (n : ℕ) : Fintype.card (Index n) = 4*n+1 := by
  simp only [Index,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

private theorem toList (P : Net B) (o : B) (h : P.gs.card ≤ n) :
    ∃ r : Index n → Clause B, ∀ w, (∀ i, Holds w (r i)) ↔ w o = true ∧ P.Model w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P.gs ≤ Fintype.card (Fin n) by simpa using h)
  let gs (j : Fin n) : Gate B :=
    if h : ∃ g, e g = j then h.choose.val else ⟨o,o,o,fun a _ => a⟩
  have eq (g : P.gs) : gs (e g) = g.val := by
    have ex : ∃ g', e g' = e g := ⟨g,rfl⟩
    unfold gs; rw [dif_pos ex,e.injective ex.choose_spec]
  refine ⟨encode gs o,?_⟩
  intro w
  rw [encode_iff]
  apply and_congr_right
  intro _
  constructor
  · intro valid g hg
    have := valid (e ⟨g,hg⟩)
    rw [eq] at this
    exact this
  · intro valid j
    by_cases hj : ∃ g, e g = j
    · unfold gs; rw [dif_pos hj]
      exact valid _ hj.choose.property
    · unfold gs; rw [dif_neg hj]

theorem local_circuit [Fintype A] {f : (A → Bool) → Bool} (h : Circuit A f n) :
    ∃ r : Index n → Clause (A ⊕ Fin n),
      (∀ x, f x = true → ∃ w, ∀ i, Holds (Sum.elim x w) (r i)) ∧
      (∀ m, (∀ i, Holds m (r i)) → f (fun a => m (.inl a)) = true) := by
  let e : A ↪ A ⊕ Fin n := ⟨Sum.inl,Sum.inl_injective⟩
  let P : Net (A ⊕ Fin n) := ⟨univ.map e,∅,by simp⟩
  have count : P.used.card = Fintype.card A := by simp [P]
  have ok (a : A) : e a ∈ P.used := mem_map.mpr ⟨a,mem_univ _,rfl⟩
  obtain ⟨Q,o,st,cost,_,out⟩ := Net.compile h P e ok
    (by rw [count,Fintype.card_sum,Fintype.card_fin,add_comm])
  have low : Q.gs.card ≤ n := by
    have c := st.cost
    rw [show P.gs.card = 0 by rfl] at c
    omega
  obtain ⟨r,spec⟩ := toList Q o low
  refine ⟨r,?_,?_⟩
  · intro x hx
    let u : A ⊕ Fin n → Bool := Sum.elim x fun _ => false
    obtain ⟨m,hm,agree⟩ := st.extend u (by simp [Net.Model,P])
    have read (a : A) : m (e a) = x a := agree _ (ok a)
    have yes := (spec m).mpr ⟨(out m hm x read).trans hx,hm⟩
    refine ⟨fun i => m (.inr i),?_⟩
    have eq : Sum.elim x (fun i => m (.inr i)) = m := by
      funext a
      cases a with
      | inl a => exact (read a).symm
      | inr _ => rfl
    rw [eq]
    exact yes
  · intro m all
    obtain ⟨yes,valid⟩ := (spec m).mp all
    exact (out m valid _ (fun _ => rfl)).symm.trans yes

end ShortClauses.Wiring
