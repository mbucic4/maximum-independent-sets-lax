import Lax490680Proofs.ClauseCover
import Lax490680Proofs.TestInterface
import Mathlib.Data.Fintype.Sum

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses
open scoped Classical

structure Stock (A Y : Type) (col : A → Y) (s L : ℕ) (bad : Finset A → Prop) where
  graph : Bool → SimpleGraph A
  proper : ∀ b x y, (graph b).Adj x y → col x ≠ col y
  cap : ∀ b, (graph b).indepNum ≤ s - b.toNat
  sturdy : ∀ b E, ¬bad E → ∀ M : Finset A, M.card ≤ 2*L →
    ∃ J : Finset A, (graph b).IsIndepSet (↑J : Set A) ∧ J.card = s - b.toNat ∧
      ∀ x ∈ J, x ∉ E ∧ x ∉ M

def Safe {X : Type} (G : SimpleGraph X) (J : Finset X) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y

theorem Safe.ind {X : Type} {G : SimpleGraph X} {J : Finset X} (h : Safe G J) :
    G.IsIndepSet (↑J : Set X) := fun _ hx _ hy _ => h _ hx _ hy

theorem safe_of_ind {X : Type} {G : SimpleGraph X} {J : Finset X}
    (h : G.IsIndepSet (↑J : Set X)) : Safe G J :=
  fun _ hx _ hy e => h hx hy e.ne e

variable {A Y P X : Type} {col : A → Y} {ty : X → Y} {s L t : ℕ}

/-- A graph with latent slots. Ordinary vertices have unit weight and slots can
carry a weight of up to four per unblocked position. -/
structure Frame (A Y P X : Type) [Fintype A] [Fintype P] (col : A → Y) (ty : X → Y) (s L t : ℕ) where
  graph : SimpleGraph X
  touch : X → P → A → Prop
  proper : ∀ x y, graph.Adj x y → ty x ≠ ty y
  colored : ∀ x p a, touch x p a → ty x ≠ col a
  upper : ∀ (I : Finset X), Safe graph I →
    ∀ w : P → A → ℕ, (∀ p a, w p a ≤ 4) →
    (∀ p, ∑ a, w p a ≤ s) →
    (∀ x ∈ I, ∀ p a, touch x p a → w p a = 0) →
    I.card + ∑ p, ∑ a, w p a ≤ t

namespace Frame
variable [Fintype A] [Fintype P] (F : Frame A Y P X col ty s L t)

structure Ready (E : Finset (P ⊕ X)) (I : Finset X) (U : Finset P) : Prop where
  safe : Safe F.graph I
  size : I.card + U.card * s = t
  clean : ∀ x ∈ I, Sum.inr x ∉ E
  exists_slot : ∀ p ∈ U, Sum.inl p ∉ E
  width : ∀ p ∈ U, ∃ M : Finset A, M.card ≤ L ∧ ∀ x ∈ I, ∀ a, F.touch x p a → a ∈ M

def success (E : Finset (P ⊕ X)) : Prop := ∃ I U, F.Ready E I U

theorem success_mono {E E' : Finset (P ⊕ X)} (h : E ⊆ E')
    (ok : F.success E') : F.success E := by
  obtain ⟨I,U,J⟩ := ok
  exact ⟨I,U,J.safe,J.size,fun x hx d => J.clean x hx (h d),
    fun p hp d => J.exists_slot p hp (h d),J.width⟩

end Frame
end Slots
