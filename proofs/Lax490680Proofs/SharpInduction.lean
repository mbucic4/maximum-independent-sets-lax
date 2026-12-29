/-
Induct on the binary exponent of the target. Each recursive step uses
just the quotient and its successor, on common positions.
-/
import Lax490680Proofs.SharpJoin
import Lax490680Proofs.SharpRaise
import Lax490680Proofs.SharpTerminal

import Lax490680.Scale

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers

variable {Y A : Type} [Fintype A] [Fintype Y]
    {col : A → Y} {s L B C D E e v₀ i v y k : ℕ} {bad : Finset A → Prop}
    {base : Stock A Y col s L bad} {γ : ℝ}

/--
---
conclusion: Lax490680.Scale.step
---
At the capped width the number of schedules pays for the child's loss.
Below the cap, decrease the height by a fixed proportion. The root in
the middle term then decreases sufficiently even after increasing the
scale and rounding to an integer.
-/
theorem scale_step {B C D E v y : ℕ} (g : Lax490680.Scale.Growth B C D E) (q : Lax490680.Scale.Large B C D E v)
    (level : v^10 < y) :
    let τ := quota B D v y
    10*B*τ ≤ y ∧ 10000*v^2 ≤ τ ∧ v^4 ≤ τ ∧ τ ≤ 2^(v/10000) ∧
    ∀ z, y-τ ≤ z → z ≤ y-τ+1 →
      loss D E (C*v) z + 2000*v^2 ≤ loss D E v y + τ/v^4 := by
  have p := sharp_rule (B := B) (C := C) (D := D) (E := E) (v := v)
    ⟨g.pos,g.high,g.tall,g.short,g.slow⟩
    ⟨q.pos,q.c,q.exp,q.bc,q.dc,q.poly,q.big⟩ level
  exact ⟨p.few,p.many,p.minsize,p.limit,p.next⟩

theorem choose_scale (g : Nested.Numbers.Growth B C D E) (q : Large B C D E v)
    (level : v^10 < y) : SharpChoice B C D E v y (C*v) (quota B D v y) := by
  have a := advance g q le_rfl
    (Nat.mul_le_mul_right v (show C ≤ C^2 by have := g.high; nlinarith))
  obtain ⟨few,many,span,limit,next⟩ := Lax490680.Scale.step
    (B := B) (C := C) (D := D) (E := E) (v := v)
    ⟨g.pos,g.high,g.tall,g.short,g.slow⟩
    ⟨q.pos,q.c,q.exp,q.bc,q.dc,q.poly,q.big⟩ level
  exact ⟨a,few,many,span,limit,next⟩

theorem nested (u : Settings B C D E e) (b : Ready base γ B C D E v₀ i v)
    (g : Goal v y k) :
    Result col s L B v₀ i v y (loss D E v y) k γ := by
  induction y using Nat.strong_induction_on generalizing A col s L bad base i v k with
  | h y ih =>
    obtain ⟨U,R,fU,fR,V,new,d,next⟩ := b.raise u
    rcases le_or_gt y (v^10) with stop|go
    · obtain ⟨a,eq⟩ := b.equi
      have l := b.big.pos
      exact terminal d b.size eq b.law (by omega) u.growth.pos b.big.big
        g.height g.low g.high stop (loss_stop (by omega) g.height stop).ge
    let τ := quota B D v y
    have pick := choose_scale u.growth b.big go
    obtain ⟨pos,lo,_,smaller,height,jump⟩ :=
      pick.span u.growth b.big go g.low g.high
    obtain ⟨low,high⟩ := target_log pos
    obtain ⟨P,X,fp,fx,ty,x,eq,child,prior⟩ :=
      ih _ smaller next (k := kid B v τ k) ⟨height,low,high⟩
    obtain ⟨T,K,fT,fK,G,F,l⟩ := b.layout u d pick lo eq child
    exact b.join u d new g pick lo jump eq child prior l

end Slots
end
