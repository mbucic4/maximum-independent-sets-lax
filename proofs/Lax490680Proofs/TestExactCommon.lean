/-
Direct common-table test by full-line interpolation. All assumptions
are finite circuit and record hypotheses. The field, grid, shared
word, traces, and auxiliaries are constructed. No proximity tester
or low-degree-testing theorem is assumed.
-/
import Lax490680Proofs.TestExactAudit
import Lax490680Proofs.TestExactJoin
import Lax490680Proofs.TestExactVolume
import Lax490680Proofs.TestExactPrime

import Lax490680.Coding

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses
namespace ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A C R I : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype A] [Fintype C] [Fintype I] {D T : Finset F}
    {d m S N : ℕ} {active : R → C → Prop}

private theorem from_ticket (a : Axes I A F)
    (input : Testable C R active S)
    (size : Fintype.card C*S + S + 1 ≤ Fintype.card (Address I D))
    (count : T.card = d+1)
    (large : 4096 ≤ Fintype.card F)
    (hj : Fintype.card (Tr I) ≤ Fintype.card F)
    (hw : wireDeg I D ≤ d) (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (room : 2*(coeffDeg I D + 4*d) ≤ Fintype.card F)
    (q : Fintype.card F ≤ N)
    (sizeA : Fintype.card A ≤ N)
    (sizeC : Fintype.card C ≤ N)
    (power : Fintype.card F ^ 39 ≤ N^4)
    (gap : 4096 * (4*Fintype.card F^39+1) ≤ L S ^ 451)
    (sum : N^17 ≤ S^2890) :
    Nonempty (Check C R active (L S ^ 451) (S^2890)) := by
  obtain ⟨l,_,fits,p,circuit,good,decode⟩ := input
  obtain ⟨r,low,cert,sound⟩ := ticket a circuit
    (D := D) (by rw [Fintype.card_fin]; omega) count large hj hw hg room
  have bound := Volume.totals T (by omega : 4 ≤ N) q (hj.trans q) sizeA sizeC power
  refine Wiring.combine (n := Fintype.card F^39) r low ?_ ?_ (bound.1.trans sum)
    (bound.2.trans sum) gap
  · intro w
    obtain ⟨u,ok⟩ := good w
    obtain ⟨x,yes⟩ := cert u
    exact ⟨x,fun c h => yes c (ok c h)⟩
  · intro x
    obtain ⟨u,pass⟩ := sound x
    obtain ⟨w,no⟩ := decode u
    exact ⟨w,fun c h => le_of_not_ge (fun ok => no c h (pass c ok))⟩

private theorem scale (p : Scale S m (Fintype.card F))
    (hc : Fintype.card C ≤ S) (input : Testable C R active S) :
    Nonempty (Check C R active (L S ^ 451) (S^2890)) := by
  let I := Fin m
  let : DecidableEq I := fun i j => Classical.propDecidable (i = j)
  let q := Fintype.card F
  let N := q^m
  have side := p.side
  have lower : 100*m^2 < q := p.lower
  have positive : m ≤ m^2 := Nat.le_self_pow (by decide) m
  have squares : S ≤ S^2 := Nat.le_self_pow (by decide) S
  have coord : m ≤ q := by omega
  have ambient : q ≤ N := Nat.le_self_pow (by omega) _
  have capacity := p.room
  have sc : S ≤ N :=
    (show S ≤ m^m by omega).trans (Nat.pow_le_pow_left coord m)
  have size : Fintype.card C*S + S + 1 ≤ m^m := by
    have := Nat.mul_le_mul_right S hc
    have h := p.size
    rw [← sq] at this
    omega
  have card : (univ : Finset F).card = q := card_univ
  obtain ⟨D,_,hd⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset F).card by omega)
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq
    (show 5*m^2+1 ≤ (univ : Finset F).card by omega)
  have count : Fintype.card (Address I D) = m^m := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hd]
  have tr : Fintype.card (Tr I) = 3*m := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have w : wireDeg I D ≤ m^2 := by
    rw [wireDeg,Fintype.card_fin,hd,sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have coeff : coeffDeg I D ≤ 3*m^2 := by
    rw [coeffDeg,tr,hd,sq,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have a : Fintype.card (I → F) ≤ N := by
    rw [Fintype.card_fun,Fintype.card_fin]
  have power : q^39 ≤ N^4 := by
    unfold N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have sum : N^17 ≤ S^2890 := by
    apply (Nat.pow_le_pow_left p.ambient 17).trans
    rw [← pow_mul]
  have hj : Fintype.card (Tr I) ≤ q := by omega
  have room : 2*(coeffDeg I D+4*(5*m^2)) ≤ q := by omega
  exact from_ticket (Axes.standard I F) input (size.trans count.ge) ht p.large hj
    (by omega) (by omega) room ambient a (hc.trans sc) power p.gap sum

end ExactLine

/--
---
conclusion: Lax490680.Coding.common
---
Encode the shared input by an error-correcting code. Interpolate the
wire values over a finite field and test restrictions to full lines.
The decoded input supplies one record. Express the local computations
by clauses and account for their multiplicities.
-/
theorem common_short {C R : Type} [Fintype C] {active : R → C → Prop} {S : ℕ}
    (hs : 2 ≤ S) (hc : Fintype.card C ≤ S) (input : Testable C R active S) :
    Nonempty (Check C R active ((Nat.log 2 S + 2)^451) (S^2890)) := by
  obtain ⟨_,_,_,_,p⟩ := ExactLine.parameters hs
  simpa only [ExactLine.L] using ExactLine.scale p hc input

end ShortClauses
