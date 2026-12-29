import Lax490680Proofs.InducedSets
import Lax490680Proofs.InducedSlots

namespace Lax490680Proofs

/-!
## A family of exactly 2^τ units

Take r = 4000 (B+1) v and μ = floor(τ / v⁴), with one fixed colour
per exterior list. A factor 2^r is reserved for packing inactive
locations together. The one-colour variant can use μ = floor(τ / v³).
-/

open Finset
open scoped Classical
noncomputable section
namespace Nested.Induced

abbrev Units (X : Type) (r : ℕ) := X × Fin (2^r)

private lemma room {B v τ r μ : ℕ} (big : 2^20*B ≤ v) (hv : 4 ≤ v)
    (er : r = 1000*B*v) (positive : 0 < μ) (pay : μ*v^3 ≤ τ) :
    512*(v+4)*μ*r ≤ τ-r := by
  have n : 1 ≤ v*μ := Nat.mul_pos (by omega) positive
  have z : r ≤ r*(v*μ) := Nat.le_mul_of_pos_right _ n
  have p := Nat.mul_le_mul_right (v^2 * μ) big
  calc
    _ ≤ 512*(2*v)*μ*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega)))
    _ ≤ _ := by
      have total : 512*(2*v)*μ*r+r ≤ τ := by
        rw [er] at z ⊢
        nlinarith only [p,z,pay,Nat.zero_le (B*(v^2*μ))]
      omega

/-- Repeated four-bin construction with one independent position per
colour. The raw X count is before replication at the 2^r fixed ranks. -/
theorem coloured {Y : Type} [Fintype Y] {B v τ : ℕ}
    (big : 2^22*(B+1) ≤ v) (low : v^4 ≤ τ) (high : τ ≤ 2^v)
    (colours : Fintype.card Y ≤ 2^(4000*(B+1)*v)) :
    ∃ (X : Type) (_ : Fintype X)
      (_ : Family (Fin (2^(τ/v^4))) X Y (4000*(B+1)*v)), Fintype.card X = 2^(τ-4000*(B+1)*v) := by
  have hv : 4 ≤ v := by norm_num at big; omega
  have pay : (τ/v^4)*v^3 ≤ τ := (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < v) (show 3 ≤ 4 by decide))).trans
      (Nat.div_mul_le_self _ _)
  have size : 2^20*(4*(B+1)) ≤ v := by norm_num at big ⊢; omega
  have pos : 0 < τ/v^4 := Nat.div_pos low (by positivity)
  have eq : 4000*(B+1)*v = 1000*(4*(B+1))*v := by ring
  exact plans colours pos ((Nat.div_le_self _ _).trans high) (room size hv eq pos pay)

variable {S X : Type} [Fintype X] {τ r : ℕ}

namespace Family
variable {Y : Type} [Fintype Y]

theorem inactive (F : Family S X Y r) (s : S) (size : Fintype.card X = 2^(τ-r)) :
    (univ.filter fun c : Units X r => ¬F.live s c.1).card ≤ Fintype.card Y * 2^(τ-r) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^r by positivity)
  have bound := (F.repeatAt (Fin (2^r))).losses s
  rw [Fintype.card_prod,size,Fintype.card_fin,← mul_assoc] at bound
  exact bound

/-- At most one quarter of one quota is needed to omit every source
that might see a slot of a competing schedule. -/
theorem budget (F : Family S X Y r) (s : S) (size : Fintype.card X = 2^(τ-r))
    (many : Fintype.card Y ≤ 2^(r/4)) (big : 8 ≤ r) (fits : r ≤ τ) :
    4 * (univ.filter fun c : Units X r => ¬F.live s c.1).card ≤ 2^(τ-r/2) := by
  apply (Nat.mul_le_mul_left 4 ((F.inactive s size).trans
    (Nat.mul_le_mul_right _ many))).trans
  rw [show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Family
end Nested.Induced
end
