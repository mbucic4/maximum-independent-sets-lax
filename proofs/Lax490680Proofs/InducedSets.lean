import Lax490680Proofs.InducedColour
import Lax490680Proofs.NestBinsSets
import Mathlib.Data.Nat.Log

import Lax490680.Placement

namespace Lax490680Proofs

/-!
## Building the induced matchings at a prescribed dyadic size

One schedule is indexed by a word with few agreements. The same
family of words is used in each of r independent location coordinates.
Unused bits are replicated uniformly. The only dimension bound needed
is of order r times the binary schedule length times its logarithm.
-/

open Finset MaximumTransversals.Bins
open scoped Classical
noncomputable section
namespace Nested.Induced

private theorem dim {d l : ℕ} [NeZero l] (size : l = 2^d * 4) :
    Fintype.card (Point (Fin l × Fin (16*4)) 4 l) = 2^((d+4)*(2^d*256)) := by
  have length : 4*l = 2^(d+4) := by
    rw [size,pow_add]
    ring
  have dim : l*(16*4) = 2^d*256 := by rw [size]; ring
  rw [Fintype.card_fun,ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    length,dim,pow_mul 2 (d+4) (2^d*256)]

/-- Explicit bit budget, suitable also for fixed numerical instances. -/
theorem layoutOf {r τ d μ : ℕ} {Y : Type} [Fintype Y]
    (colours : Fintype.card Y ≤ 2^r) (many : μ ≤ 2^d)
    (room : (d+4)*(2^d*256)*r ≤ τ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Family (Fin (2^μ)) X Y r), Fintype.card X = 2^τ := by
  let l := 2^d * 4
  let n := (d+4)*(2^d*256)*r
  let : NeZero l := ⟨by unfold l; positivity⟩
  let X := Fin r → Point (Fin l × Fin (16*4)) 4 l
  let Z := Fin (2^(τ-n))
  obtain ⟨T,len,small⟩ := Lax490680.Intersections.sets (by decide : 0 < 4)
    (Nat.pow_pos (by decide : 0 < 2)) (show l = 2^d * 4 from rfl)
    (Nat.pow_le_pow_right (by decide : 0 < 2) many)
  have size : Fintype.card X = 2^n := by
    rw [Fintype.card_fun,Fintype.card_fin,dim (show l = 2^d * 4 from rfl)]
    exact (pow_mul _ _ _).symm
  obtain ⟨code⟩ : Nonempty (Y ↪ (Fin r → Bool)) := by
    exact Function.Embedding.nonempty_of_card_le (by simpa using colours)
  refine ⟨X × Z,inferInstance,(Centred.many code T len small).repeatAt Z,?_⟩
  rw [Fintype.card_prod,size,Fintype.card_fin,← pow_add,Nat.add_sub_of_le (show n ≤ τ from room)]

/-- For at most 2^μ schedules, take the next power of two as the
agreement bound. Here 1 ≤ μ ≤ 2^v. -/
theorem family {r τ v μ : ℕ} {Y : Type} [Fintype Y]
    (colours : Fintype.card Y ≤ 2^r) (pos : 0 < μ) (cap : μ ≤ 2^v)
    (room : 512*(v+4)*μ*r ≤ τ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Family (Fin (2^μ)) X Y r), Fintype.card X = 2^τ := by
  let d := Nat.clog 2 μ
  have enough : μ ≤ 2^d := Nat.le_pow_clog (by decide) μ
  have small : d ≤ v := Nat.clog_le_of_le_pow cap
  have twice : 2^d ≤ 2*μ := by
    have le : d ≤ Nat.log 2 μ + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) μ).le
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ pos.ne')
  apply layoutOf colours enough
  calc
    _ ≤ (v+4)*(2*μ*256)*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.add_le_add_right small _) (Nat.mul_le_mul_right _ twice))
    _ = 512*(v+4)*μ*r := by ring
    _ ≤ τ := room

/--
---
conclusion: Lax490680.Placement.family
assumptions:
  - Lax490680.Intersections.sets
---
For each digit sum the entries indexed by a low-intersection set and take
one of four consecutive bins. A translation forces the chosen bin and
alters each other bin by at most one step. Separate the exceptional sets
by giving different colours distinct binary centres.
-/
theorem matching {r τ v μ : ℕ} {Y : Type} [Fintype Y]
    (colours : Fintype.card Y ≤ 2^r) (pos : 0 < μ) (cap : μ ≤ 2^v)
    (room : 512*(v+4)*μ*r ≤ τ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Lax490680.Placement.Family (Fin (2^μ)) X Y r), Fintype.card X = 2^τ := by
  obtain ⟨X,f,F,size⟩ := family colours pos cap room
  let G (i : Y) : Lax490680.Placement.Plan (Fin (2^μ)) X r :=
    ⟨(F.plan i).bin,(F.plan i).move,(F.plan i).zero,(F.plan i).inj,(F.plan i).onto,(F.plan i).meet⟩
  exact ⟨X,f,⟨G,fun s x i j hi hj => F.exclusive s x i j (fun n => n hi) (fun n => n hj)⟩,size⟩

theorem plans {r τ v μ : ℕ} {Y : Type} [Fintype Y]
    (colours : Fintype.card Y ≤ 2^r) (pos : 0 < μ) (cap : μ ≤ 2^v)
    (room : 512*(v+4)*μ*r ≤ τ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Family (Fin (2^μ)) X Y r), Fintype.card X = 2^τ := by
  classical
  obtain ⟨X,f,F,size⟩ := Lax490680.Placement.family colours pos cap room
  let G (i : Y) : Plan (Fin (2^μ)) X r :=
    ⟨(F.plan i).bin,(F.plan i).move,(F.plan i).zero,(F.plan i).inj,(F.plan i).onto,(F.plan i).meet⟩
  exact ⟨X,f,⟨G,fun s x i j hi hj =>
    F.exclusive s x i j (not_not.mp hi) (not_not.mp hj)⟩,size⟩

end Nested.Induced
end
