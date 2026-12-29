import Lax490680Proofs.SlotResult
import Lax490680Proofs.SharpBudget

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers

structure Settings (B C D E e : ℕ) : Prop where
  growth : Nested.Numbers.Growth B C D E
  large : 69360 ≤ e
  scale : 6*e+3 ≤ B

structure Ready {Y A : Type} [Fintype Y] [Fintype A] {col : A → Y}
    {s L : ℕ} {bad : Finset A → Prop} (base : Stock A Y col s L bad)
    (γ : ℝ) (B C D E v₀ i v : ℕ) : Prop where
  big : Large B C D E v
  index : i ≤ v
  init : v₀ ≤ v
  size : BlockSize γ v (Fintype.card A) (Fintype.card Y) s
  equi : ∃ a, Equi col a
  law : Law bad B v₀ v
  cost : 10000000*v^2 ≤ L
  price : 32*toll (16*v) ≤ Fintype.card A

structure Goal (v y k : ℕ) : Prop where
  height : v^8 ≤ y
  low : 2^y ≤ k
  high : k < 2^(y+1)

variable {Y A U R : Type} [Fintype A] [Fintype Y] [Fintype U] [Fintype R]
    {col : A → Y} {s L B C D E e v₀ i v w : ℕ} {bad : Finset A → Prop}
    {base : Stock A Y col s L bad} {V : U → Prop} {γ : ℝ}

omit [Fintype Y] in
theorem Lifted.shape (p : Lifted col s L B v bad V R) : Fintype.card R = Fintype.card U ^ B := by
  rw [p.copies,p.units]

theorem next_cost (hv : 10000000 ≤ v) (hw : w ≤ v^2) :
    10000000*w^2 ≤ allowance v := by
  calc
    _ ≤ v*(v^2)^2 := Nat.mul_le_mul hv (Nat.pow_le_pow_left hw _)
    _ ≤ v^16 := by
      rw [←pow_mul,←pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ 2^v := power16 v (by omega)
    _ ≤ _ := mono (by omega)

theorem Ready.advance (u : Settings B C D E e) (b : Ready base γ B C D E v₀ i v)
    (p : Lifted col s L B v bad V R)
    (new : Stock (Growth V R A) Y (Vol.growthTag V R col)
      (raisedValue B v s) (allowance v) (faulty V R (allowance v) bad)) :
    Ready new γ B C D E v₀ (i+1) (C*v) := by
  have grow := u.growth.high
  have big := b.big.big
  have hi := b.big.pos
  have step := Nested.Numbers.advance u.growth b.big le_rfl
    (Nat.mul_le_mul_right v (show C ≤ C^2 by nlinarith))
  have more := Nat.mul_le_mul_right v grow
  have next : v+1 ≤ C*v := by nlinarith
  obtain ⟨a,eq⟩ := b.equi
  exact ⟨b.big.up step.forward,by have := b.index; omega,b.init.trans step.forward,
    Vol.grow b.size p.units p.copies p.count (by nlinarith),
    Vol.growth_color eq V R,
    Law.advance b.law V R (by omega) u.growth.pos (by omega) step.ub p.units p.shape,
    next_cost hi step.ub,(rise_price hi step.ub).trans ((mono (by omega)).trans
      (Vol.limits b.size p.units p.copies p.count).1)⟩

end Slots
end
