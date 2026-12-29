import Lax490680Proofs.ProbCount
import Lax490680Proofs.NestFault

namespace Lax490680Proofs

/-!
## Faults inside a block

Use the graph construction's actual predicate Nested.faulty. The abstract
property below can be instantiated on an arbitrary subset of physical
coordinates. It handles mixtures of direct subblock erasures and erasures
tested from their constituent ground copies.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Nested

variable {A C D Ω X : Type}

section Group
variable [Fintype Ω] [Fintype C] [Fintype D]
    {Z : Ω → Finset X} {U : Finset X} {p : ℝ}

/-- The only separation needed here is between different units c.
Objects with a common c can overlap arbitrarily. -/
theorem damaged_rate (L : ℕ) (B : C → Finset X) (E : C → D → Ω → Prop)
    (hp : 0 ≤ p) (each : ∀ c d, Rare Z (B c) (E c d) p)
    (sub : ∀ c, B c ⊆ U) (sep : ∀ i j, j ≠ i → Disjoint (B j) (B i)) :
    Rare Z U (fun x => L < (damaged (fun c d => E c d x)).card)
      ((Fintype.card C * (Fintype.card D * p))^L) := by
  let F := fun c x => ∃ d : D, E c d x
  have hc : ∀ c ∈ (univ : Finset C), Rare Z (B c) (F c) (Fintype.card D * p) := by
    intro c _
    simpa [F] using Rare.join univ (E c) (fun d _ => each c d)
  let r := (Fintype.card C : ℝ) * (Fintype.card D * p)
  have hr : 0 ≤ r := by unfold r; positivity
  have h : Rare Z U (Many univ F (L+1)) (r^L) := by
    apply rare_many L (mul_nonneg (Nat.cast_nonneg _) hp) hr hc
      (fun c _ => sub c) (fun i _ j _ => sep i j)
    · linarith
    · rw [card_univ]
      change r ≤ _
      linarith
  apply h.equiv
  intro x
  simp only [Many]
  exact_mod_cast (show L+1 ≤ (damaged (fun c d => E c d x)).card ↔ _ from Iff.rfl)

end Group

/-- A bound for the block's fault test, uniform in the surrounding graph
and stable under increasing events on all coordinates outside this block. -/
def Reliable (bad : Finset A → Prop) (t p : ℝ) : Prop :=
  ∀ {Ω X : Type} [Fintype Ω] (Z : Ω → Finset X) (U : Finset X)
    (B : A → Finset X) (E : Ω → Finset A),
    (∀ a, Rare Z (B a) (fun x => a ∈ E x) t) →
    (∀ a, B a ⊆ U) →
    (∀ a b, b ≠ a → Disjoint (B b) (B a)) →
    Rare Z U (fun x => bad (E x)) p

section Reliable
variable {bad : Finset A → Prop} {p t p' t' : ℝ}

lemma Reliable.relax (h : Reliable bad t p) (ht : t' ≤ t) (hp : p ≤ p') :
    Reliable bad t' p' := by
  intro Ω X _ Z U B E each sub sep
  exact (h Z U B E (fun a => (each a).relax ht) sub sep).relax hp

end Reliable

theorem block_margin {v u B L : ℕ} (hv : 1 ≤ v) (hu : u ≤ v^2)
    (hl : 100*B*v + 4 ≤ L) : risk (v*L) ≤ risk (100*B*u + 4) := by
  apply risk_mono
  have h := Nat.mul_le_mul_left v hl
  have := Nat.mul_le_mul_left (100*B) hu
  linarith

end MaximumTransversals.Prob
end
