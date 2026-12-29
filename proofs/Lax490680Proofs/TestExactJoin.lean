/-
Join the local circuits to one Boolean clause table. Auxiliary wires
are private to each (sender,tape). If a tape fails, some occurrence in
its own list fails for every private filling. Each list has 4n+1 slots.
-/
import Lax490680Proofs.TestExactLocal
import Lax490680Proofs.CosetCount

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.Wiring
open Frequencies MaximumTransversals.Proximity MaximumTransversals.Scalar.Coset

variable {B C T R : Type} {n Q L : ℕ}

abbrev Home (B C T : Type) (n : ℕ) := B ⊕ C × T × Fin n

def address (c : C) (t : T) : B ⊕ Fin n → Home B C T n :=
  Sum.elim Sum.inl fun j => .inr (c,t,j)

def labelled (c : C) (t : T) (r : Clause (B ⊕ Fin n)) : Clause (Home B C T n) :=
  fun i => (address c t (r i).1, (r i).2)

def project (m : Home B C T n → Bool) (x : B) : Bool := m (.inl x)

private theorem weight {I : Type} [Fintype I] (s : Finset I)
    (hp : 0 < Fintype.card I) (hq : 0 < Q) (h : Fintype.card I ≤ Q * s.card) :
    1 / (Q : ℝ) ≤ ∑ _ ∈ s, 1 / (Fintype.card I : ℝ) := by
  have pq : (0 : ℝ) < Q := by exact_mod_cast hq
  have pi : (0 : ℝ) < Fintype.card I := by exact_mod_cast hp
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ pq pi, one_mul, mul_comm]
  exact_mod_cast h

private theorem count_bad [Fintype T]
    (p : C → T → (B → Bool) → Prop) (r : C → T → Index n → Clause (B ⊕ Fin n))
    (ok : ∀ c t m, (∀ i, Holds m (r c t i)) → p c t (fun b => m (.inl b)))
    (m : Home B C T n → Bool) (c : C) :
    miss (fun t => p c t (project m)) ≤
      (univ.filter (fun i : T × Index n => ¬Holds m (labelled c i.1 (r c i.1 i.2)))).card := by
  let bad := univ.filter (fun i : T × Index n => ¬Holds m (labelled c i.1 (r c i.1 i.2)))
  have sub : univ.filter (fun t => ¬p c t (project m)) ⊆ bad.image Prod.fst := by
    intro t ht
    by_contra no
    apply (mem_filter.mp ht).2
    apply ok c t (fun a => m (address c t a))
    intro i
    by_contra fail
    exact no (mem_image.mpr ⟨(t,i), mem_filter.mpr ⟨mem_univ _,fail⟩, rfl⟩)
  exact (card_le_card sub).trans card_image_le

theorem combine [Fintype B] [Fintype C] [Fintype T] [Nonempty T]
    {active : R → C → Prop} (p : C → T → (B → Bool) → Prop)
    (circuit : ∀ c t, Circuit B (fun x => decide (p c t x)) n)
    (good : ∀ w, ∃ x, ∀ c, ¬active w c → ∀ t, p c t x)
    (bad : ∀ x, ∃ w, ∀ c, active w c →
      Fintype.card T ≤ 4096 * miss (fun t => p c t x))
    (bits : Fintype.card B + Fintype.card C * (Fintype.card T * n) ≤ L)
    (count : Fintype.card T * (4*n+1) ≤ L)
    (gap : 4096*(4*n+1) ≤ Q) :
    Nonempty (Check C R active Q L) := by
  choose r supply valid using fun c t => local_circuit (circuit c t)
  choose decode low using bad
  let I := T × Index n
  have size : Fintype.card I = Fintype.card T * (4*n+1) := by
    rw [Fintype.card_prod,index_size]
  have pos : 0 < Fintype.card I := Fintype.card_pos
  have pi : (0 : ℝ) < Fintype.card I := by exact_mod_cast pos
  refine ⟨{
    B := Home B C T n
    I := I
    bits := by
      rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
      exact bits
    count := by rw [size]; exact count
    record := fun m => decode (project m)
    μ := fun _ _ => 1 / (Fintype.card I : ℝ)
    q := fun c i => labelled c i.1 (r c i.1 i.2)
    mass := ?_
    pos := fun _ _ => (one_div_pos.mpr pi).le
    honest := ?_
    reject := ?_
  }⟩
  · intro c
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self pi.ne']
  · intro w
    obtain ⟨x,hx⟩ := good w
    have aux (c : C) (t : T) : ∃ y, ¬active w c → ∀ i, Holds (Sum.elim x y) (r c t i) := by
      by_cases h : active w c
      · exact ⟨fun _ => false, fun hn => (hn h).elim⟩
      · obtain ⟨y,hy⟩ := supply c t x (decide_eq_true (hx c h t))
        exact ⟨y,fun _ => hy⟩
    choose y yes using aux
    let m : Home B C T n → Bool := Sum.elim x fun i => y i.1 i.2.1 i.2.2
    refine ⟨m,?_⟩
    intro c hc i _
    have eq : (fun a => m (address c i.1 a)) = Sum.elim x (y c i.1) := by
      funext a
      cases a <;> rfl
    change Holds (fun a => m (address c i.1 a)) (r c i.1 i.2)
    rw [eq]
    exact yes c i.1 hc i.2
  · intro m c hc
    apply weight _ pos (by omega)
    have enough := (low (project m) c hc).trans (Nat.mul_le_mul_left 4096
      (count_bad p r (fun c t m h => of_decide_eq_true (valid c t m h)) m c))
    rw [size]
    exact (Nat.mul_le_mul_right (4*n+1) enough).trans (by
      rw [mul_right_comm 4096]
      exact Nat.mul_le_mul_right _ gap)

end ShortClauses.Wiring
