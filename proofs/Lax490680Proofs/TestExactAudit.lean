/-
From success on random joint tapes to a single decoded assignment.
The decoder of the shared table never depends on which predicate was
tested, even though all the private witnesses can differ.
-/
import Lax490680Proofs.TestExactBoard
import Lax490680Proofs.TestExactNet

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A C I U V : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype A] [Fintype I] [Fintype U] [Fintype V] {D T : Finset F} {d n : ℕ}

def Almost (p : U → Prop) : Prop := 4096 * miss p ≤ Fintype.card U

private theorem covers {p q : U → Prop}
    (h : ∀ z, p z → q z) : miss q ≤ miss p :=
  card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _,fun a => (mem_filter.mp hz).2 (h z a)⟩

private theorem Almost.left [Nonempty V] {p : U × V → Prop} (h : Almost p)
    (q : U → Prop) (g : ∀ z, p z → q z.1) : Almost q := by
  have e : miss (fun z : U × V => q z.1) = miss q * Fintype.card V := by
    simp only [miss_sum, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_comm, ← card_univ (α := V)]
    exact sum_const_nat (fun _ _ => rfl)
  have f := (Nat.mul_le_mul_left 4096 (covers (q := fun z => q z.1) g)).trans h
  rw [e,Fintype.card_prod,← mul_assoc] at f
  exact Nat.le_of_mul_le_mul_right f Fintype.card_pos

private theorem Almost.right [Nonempty U] {p : U × V → Prop} (h : Almost p)
    (q : V → Prop) (g : ∀ z, p z → q z.2) : Almost q := by
  have e : Almost (fun z : V × U => p ((Equiv.prodComm V U) z)) := by
    unfold Almost at h ⊢
    have swap : miss (fun z : V × U => p ((Equiv.prodComm V U) z)) = miss p := by
      rw [miss_sum,miss_sum]
      exact Fintype.sum_equiv (Equiv.prodComm V U) _ _ fun _ => rfl
    rw [swap,Fintype.card_prod,mul_comm (Fintype.card V)]
    rw [Fintype.card_prod] at h
    exact h
  exact e.left q (fun z => g (z.2,z.1))

theorem audit (a : Axes I A F) (H : C → Data I D)
    (count : T.card = d+1)
    (large : 4096 ≤ Fintype.card F)
    (room : 2*(coeffDeg I D + 4*d) ≤ Fintype.card F)
    (enough : D.card ≤ d)
    (x : Vault C I A T × F → Bool) (c : C)
    (good : Almost (Ticket a H (entries x) c)) :
    Satisfies (H c) (decoded a d (main (entries x))) := by
  let v := entries x
  have left := good.left (Pass d (main v)) fun _ h => Audit.pass count h.1
  have right := good.right
    (fun z => Pass d (quot v c) z.1 ∧ Gate a (H c) (main v) (quot v c) z.2)
    fun _ h => ⟨Audit.pass count h.2.1,h.2.2.result⟩
  have low := right.left (Pass d (quot v c)) fun _ h => h.1
  have eq := right.right (Gate a (H c) (main v) (quot v c)) fun _ h => h.2
  exact verify a (H c) (main v) (quot v c) large room enough left low
    ((Nat.mul_le_mul_right _ (show 16 ≤ 4096 by decide)).trans eq)

theorem ticket (a : Axes I A F) [Fintype C] {p : C → (U → Bool) → Bool}
    (circuit : ∀ c, Lax490680.Coding.Circuit U (p c) n)
    (size : Fintype.card C*n + Fintype.card U + 1 ≤ Fintype.card (Address I D))
    (count : T.card = d+1)
    (large : 4096 ≤ Fintype.card F)
    (hj : Fintype.card (Tr I) ≤ Fintype.card F)
    (hw : wireDeg I D ≤ d) (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (room : 2*(coeffDeg I D + 4*d) ≤ Fintype.card F) :
    ∃ r : C → Tape A → ((Vault C I A T × F) → Bool) → Prop,
      (∀ c t, Formula.Small (Fintype.card F) 19 (r c t)) ∧
      (∀ u, ∃ x, ∀ c, p c u = true → ∀ t, r c t x) ∧
      (∀ x, ∃ u, ∀ c, Almost (fun t => r c t x) → p c u = true) := by
  obtain ⟨H,make,check⟩ := wire_grid circuit size
  refine ⟨fun c t x => Ticket a H (entries x) c t,
    ticket_small a H T (by omega) le_rfl hj,?_,?_⟩
  · intro u
    obtain ⟨w,ok⟩ := make u
    obtain ⟨x,yes⟩ := ticket_honest a H count hw hg w
    exact ⟨x, fun c h => yes c (ok c h)⟩
  · intro x
    obtain ⟨u,good⟩ := check (decoded a d (main (entries x)))
    exact ⟨u,fun c h => good c (audit a H count large room (by omega) x c h)⟩

end ShortClauses.ExactLine
