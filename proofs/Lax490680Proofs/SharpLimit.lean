import Lax490680Proofs.SharpChild
import Lax490680Proofs.SlotInner

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers

variable {B v τ q r : ℕ}

def meshBits (B v : ℕ) := (200*B+100)*v
def capacity (B v τ : ℕ) := 2^(τ-1500*(B+1)*v)
def extraLoss (v τ : ℕ) := 2^(τ-1000*v^2)
def outRows (v τ : ℕ) := 2^(τ-10*v)

structure Limits (B v τ : ℕ) : Prop where
  low : 1 ≤ τ
  span : 2*radius B v + v + 10 ≤ τ
  width : 32 ≤ 2^(meshBits B v)
  fits : meshBits B v ≤ τ
  grant : 2*omissions B v τ < 2^τ
  small : 2*extraLoss v τ ≤ omissions B v τ
  bound : 2*omissions B v τ + 2^v * (2^(τ-radius B v) + 2*omissions B v τ) ≤ capacity B v τ
  medium : capacity B v τ < 2^(3*τ)
  seat : 2*(3*τ)*capacity B v τ*(2^(meshBits B v))^4*(1000*(3*τ)) ≤ outRows v τ
  mark : 2*((3*τ)*(500*(3*τ))) ≤ allowance v

theorem limits (big : 1000000000*(B+1) ≤ v) (many : 10000*v^2 ≤ τ) (upper : τ ≤ 2^v) :
    Limits B v τ := by
  have large : 100 ≤ v := by omega
  have pos : v ≤ v^2 := by nlinarith
  have small := Nat.mul_le_mul_right v big
  have lower : v ≤ (B+1)*v := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have span : 2*radius B v + v + 10 ≤ τ := by unfold radius; nlinarith
  have room : radius B v ≤ v^2 := by unfold radius; nlinarith
  have high : 100*v ≤ radius B v := by unfold radius; nlinarith
  have pay : 1500*(B+1)*v + 4*(meshBits B v) + 50*v ≤ radius B v := by
    unfold meshBits radius
    nlinarith
  have low : 100*v ≤ meshBits B v := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega,span,?_,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact mono (a := 5) (by omega)
  · unfold omissions
    rw [Nat.mul_comm,←pow_succ]
    exact strict (by omega)
  · unfold extraLoss omissions
    rw [Nat.mul_comm,←pow_succ]
    exact mono (by omega)
  · let d := τ-radius B v/2
    have le : 1500*(B+1)*v+10*v ≤ radius B v/2 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      unfold radius
      nlinarith
    have a : 2*omissions B v τ ≤ 2^(d+1) := by
      rw [pow_succ,Nat.mul_comm 2]
      exact le_rfl
    have b := plus _ _ (mono (show τ-radius B v ≤ d+1 by unfold d; omega)) a
    have c := Nat.mul_le_mul_left (2^v) b
    rw [←pow_add] at c
    refine (plus _ _ (a.trans (mono (by omega))) c).trans (mono ?_)
    unfold d
    omega
  · exact strict (by omega)
  · have use : 4*meshBits B v + 20*v ≤ 1500*(B+1)*v := by unfold meshBits; nlinarith
    have h : 1500*(B+1)*v ≤ τ := by omega
    calc
      _ ≤ (2^3*2^v)*capacity B v τ*(2^(meshBits B v))^4*(2^12*2^v) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) (by omega)
      _ ≤ _ := by
        unfold capacity outRows
        rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add,←pow_add]
        exact mono (by omega)
  · calc
      _ ≤ 2^14 * (2^v)^2 := by nlinarith [Nat.pow_le_pow_left upper 2]
      _ ≤ _ := by
        rw [←pow_mul,←pow_add]
        exact mono (by omega)

end Slots
end
