import Lax490680Proofs.SampleLift
import Lax490680Proofs.SampleMixed
import Lax490680Proofs.CapGraph

namespace Lax490680Proofs

/-! A terminal bundle on any fixed collection of the two targets. -/

open Finset MaximumTransversals.Prob
open scoped Classical
noncomputable section
namespace Slots

private theorem terminal_pow {n : ℕ} (h : 256 ≤ n) : n^20 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have step := Nat.pow_le_pow_left (show 64*(n+1) ≤ 65*n by omega) 20
    rw [mul_pow, mul_pow] at step
    have le : (n+1)^20 ≤ 2*n^20 := by omega
    rw [pow_succ (2:ℕ) n]
    omega

theorem terminal_score {v y Z : ℕ} (hv : 256 ≤ v) (hy : y ≤ v^10) (hz : y ≤ Z+v) :
    y+2+score y Z ≤ testCost v := by
  have large : y^2 ≤ 2^v := by
    refine (Nat.pow_le_pow_left hy 2).trans ?_
    rw [← pow_mul]
    exact terminal_pow hv
  have lo : y ≤ y^2 := by nlinarith
  have top : 4 ≤ 2^v := (by decide : 4 ≤ 2^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  unfold score testCost
  have extra : 2^(y-Z) ≤ 2^v := Nat.pow_le_pow_right (by decide) (by omega)
  have h : 2^v ≤ 2^(8*v-3) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul (show 4 ≤ v by omega) h
  omega

variable {P X Y A U D I Ω T : Type}
  {p t q : ℝ} [Fintype Ω] [Fintype T] {Z : Ω → Finset T}
  [Fintype I] [Fintype P] [Fintype X]

omit [Fintype I] in
theorem Mixed.slice {E : Ω → Finset ((I × P) ⊕ (I × X))} (m : Mixed Z E p t)
    {bad : Finset (P ⊕ X) → Prop} (h : Stable bad p t q) (i : I) :
    Rare Z univ (fun x => bad (Frame.slice (E x) i)) q := by
  obtain ⟨B,each,sep⟩ := m
  let f : P ⊕ X → (I × P) ⊕ I × X := Sum.map (Prod.mk i) (Prod.mk i)
  apply h Z _ (B ∘ f) (fun x => Frame.slice (E x) i) _ (fun _ => subset_univ _)
  · intro a b ne
    apply sep
    intro he
    apply ne
    cases a <;> cases b <;> simp [f] at he ⊢ <;> exact he
  · intro a
    have eq : ∀ x, f a ∈ E x ↔ a ∈ Frame.slice (E x) i :=
      by intro x; simp [f,Frame.slice]
    cases a <;> exact (each _).equiv eq

variable [Fintype A] [Fintype U] [Fintype D]
    {V : U → Prop} {bad : Finset A → Prop} {col : A → Y}
    {ty : Gate V D A → Y} {s L k B v₀ i v y Z₀ : ℕ} {f : I → ℕ}

theorem Frame.bundle_low
    (F : ∀ i:I, Frame A Y (Latent V D) (Gate V D A) col ty s L (f i))
    (size : ∑ i, f i = k) (law : Law bad B v₀ v)
    (hv : 256 ≤ v) (hb : 1 ≤ B)
    (units : Fintype.card U = 2^(16*v)) (copies : Fintype.card D = Fintype.card U ^ B)
    (small : y ≤ v^10) (stop : y ≤ Z₀+v) (few : Fintype.card I ≤ 2^(y+1))
    (success : ∀ j E, ¬exposed V D (2^(8*v-3)) bad E → (F j).success E) :
    (Frame.bundle F size).Low B v₀ i v y Z₀ := by
  let R := sample (tag (P := I × Latent V D) (ty ∘ Prod.snd : I × _ → _))
    (rates (MaximumTransversals.Prob.p B v) (exRate B v₀ i))
  have m : Mixed R R (MaximumTransversals.Prob.p B v) (exRate B v₀ i) :=
    sample_mixed _ (risk_pos _).le (t_range _ _ _).1
  let badAt (j : I) := fun π => exposed V D (2^(8*v-3)) bad (Frame.slice (R π) j)
  have one (j : I) (_ : j ∈ (univ : Finset I)) : chance (badAt j) ≤ risk (testCost v) :=
    (m.slice (law.expose V D hv hb units copies) j).upper
  have sub : ∀ π, ¬(Frame.bundle F size).success (R π) → ∃ j ∈ univ, badAt j π := by
    intro π h
    by_contra! no
    exact h (Frame.bundle_success F size _ (fun j => success j _ (no j (mem_univ j))))
  exact ⟨inferInstance,inferInstance,inferInstance,
    (mono sub).trans ((join_bound univ badAt one).trans
      (risk_cost (card_univ.le.trans few) (by have := terminal_score hv small stop; omega)))⟩

end Slots
end
