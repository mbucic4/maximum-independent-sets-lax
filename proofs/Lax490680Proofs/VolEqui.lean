/-
Equal color classes are preserved by the three layouts. The common
multiplicity is recorded explicitly to keep all divisions out of the
list-size accounting.
-/
import Lax490680Proofs.Vol
import Lax490680Proofs.SampleLow
import Lax490680Proofs.CapPlans

namespace Lax490680Proofs

namespace Slots
open Finset MaximumTransversals.Shuffles
open scoped Classical
noncomputable section

def Equi {A Y : Type} [Fintype A] (col : A → Y) (t : ℕ) : Prop :=
  ∀ y, (∑ a, if col a = y then 1 else 0) = t

namespace Equi
variable {A Y X : Type} [Fintype A] [Fintype X] {col : A → Y} {ty : X → Y}
  {t x : ℕ}

theorem ident (Y : Type) [Fintype Y] : Equi (id : Y → Y) 1 := by
  intro y
  simp

theorem card [Fintype Y] (e : Equi col t) :
    Fintype.card A = Fintype.card Y * t := by
  calc
    _ = ∑ a : A, ∑ y : Y, if col a = y then 1 else 0 := by simp
    _ = _ := by rw [sum_comm]; simp [e _]

theorem width [DecidableEq Y] (e : Equi col t) (y : Y) :
    (fibre col y).card = t := by
  have g : (∑ a, if col a = y then 1 else 0) = t := by
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (e y)
    by_cases h : col a = y <;> simp [h]
  simpa [fibre] using g

theorem balanced [Fintype Y] (e : Equi col t) (large : 100 ≤ Fintype.card Y) :
    Balanced col := by
  intro y
  change 100*(fibre col y).card ≤ Fintype.card A
  rw [e.width,e.card]
  exact Nat.mul_le_mul_right _ large

theorem left (e : Equi col t) (U : Type) [Fintype U] :
    Equi (col ∘ (Prod.snd : U × A → A)) (Fintype.card U*t) := by
  intro y
  rw [Fintype.sum_prod_type]
  simp only [Function.comp_apply,e y,sum_const,card_univ,Nat.nsmul_eq_mul]

theorem right (e : Equi col t) (U : Type) [Fintype U] :
    Equi (col ∘ (Prod.fst : A × U → A)) (Fintype.card U*t) := by
  intro y
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [Function.comp_apply,e y,sum_const,card_univ,Nat.nsmul_eq_mul]

theorem sum (e : Equi col t) (f : Equi ty x) : Equi (Sum.elim col ty) (t+x) := by
  intro y
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (·+·) (e y) (f y)

theorem listSize {P : Type} [Fintype P] [DecidableEq Y]
    {γ : ℝ} {a s v y q k : ℕ} (e : Equi ty x)
    (b : BlockSize γ v a q s)
    (f : FrameSize γ v y a q k (Fintype.card P) x) :
    ListSize v y P ty := by
  intro j
  have eq : (fibre (tag (P := P) ty) j).card =
      ∑ o : P ⊕ X, if tag ty o = j then 1 else 0 := by simp [fibre]
  rw [eq,Fintype.sum_sum_type]
  cases j with
  | none => simpa [tag] using f.cores b
  | some z =>
    have h : (∑ a, if ty a = z then 1 else 0) = x := by
      refine Eq.trans (sum_congr rfl fun a _ => ?_) (e z)
      by_cases h : ty a = z <;> simp [h]
    simp [tag,h,f.wings]

end Equi
end
end Slots
