import Lax490680Proofs.CapPlans

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

variable {C W D A Z Y B : Type} {V : C → Prop} {s : C → ℕ}
    {t L price gap lim x r : ℕ} {col : A → Y} {ty : Z → Y}

abbrev Latent (V : C → Prop) (D : Type) := {c // ¬V c} × D
abbrev Gate (V : C → Prop) (D A : Type) := {c // V c} × D × A × Label
abbrev Output (V : C → Prop) (D A Z : Type) := Gate V D A ⊕ Z

def shade (V : C → Prop) (D : Type) (col : A → Y) (ty : Z → Y) :
    Output V D A Z → Y := Sum.elim (fun x => col x.2.2.1) ty

def origin : Output V D A Z → Location C D A Z
  | .inl (c,d,a,_) => .inl (c.val,d,a)
  | .inr z => .inr z

/-- All old edges coexist. A bundle certificate can use just one layout. -/
structure Board [Fintype D] [Fintype A] (P : Plan C W D A Z V s t L price)
    (col : A → Y) (ty : Z → Y) (r x : ℕ) where
  graph : SimpleGraph Z
  touch : Z → C → D → A → Prop
  proper : ∀ i j, graph.Adj i j → ty i ≠ ty j
  colored : ∀ z c d a, touch z c d a → ty z ≠ col a
  body : C → D → SimpleGraph A
  color : ∀ c d a b, (body c d).Adj a b → col a ≠ col b
  value : C → D → ℕ
  plain : ∀ c, ¬V c → ∀ d, value c d = r
  size : ∀ c d, (body c d).indepNum ≤ value c d
  large : ∀ c d, Fintype.card A ≤ 3*value c d
  subtotal : ∀ c, ∑ d, value c d ≤ s c
  part : W → C → Finset Z
  part_le : ∀ w c, (part w c).card ≤ x
  coverZ : ∀ w z, (∃ c ∈ P.kept w, z ∈ part w c) ∨ ∃ c, .inr z ∈ P.portion w c
  upper : ∀ w c, ∀ I : Finset Z, Safe graph I → ∀ u : D → A → ℕ,
    (∀ d a, u d a ≤ 4) → (∀ d, ∑ a, u d a ≤ value c d) →
    (∀ z ∈ I, ∀ d a, touch z c d a → u d a = 0) →
    (I ∩ part w c).card + ∑ d, ∑ a, u d a ≤ s c

variable [Fintype D] [Fintype A] {P : Plan C W D A Z V s t L price}

namespace Board
variable (F : Board P col ty r x) (q : C → D → Clause B)

def assertsBit (q : C → D → Clause B) (v : Output V D A Z) (b : B) (u : Bool) : Prop :=
  ∃ c d a j, v = .inl (c,d,a,some j) ∧ q c.val d j = (b,u)

def sends (v : Output V D A Z) (i : C) : Prop :=
  ∃ c d a, v = .inl (c,d,a,none) ∧ c.val = i

def old : Output V D A Z → Output V D A Z → Prop
  | .inr z, .inr y => F.graph.Adj z y
  | .inr z, .inl (c,d,a,_) => F.touch z c.val d a
  | .inl _, .inr _ => False
  | .inl (c,d,a,l), .inl (c',d',b,m) =>
      c = c' ∧ d = d' ∧ ((F.body c.val d).Adj a b ∧ l = m ∨ l ≠ m)

def arrow (v u : Output V D A Z) : Prop :=
  F.old v u ∨ (∃ b, assertsBit q v b true ∧ assertsBit q u b false) ∨
    (∃ i, sends v i ∧ P.marks i (origin u))

def build : SimpleGraph (Output V D A Z) where
  Adj v u := shade V D col ty v ≠ shade V D col ty u ∧
    (F.arrow q v u ∨ F.arrow q u v)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def contact (v : Output V D A Z) (p : Latent V D) (a : A) : Prop :=
  shade V D col ty v ≠ col a ∧
    ((∃ z, v = .inr z ∧ F.touch z p.1.val p.2 a) ∨
     (∃ i, sends v i ∧ P.marks i (.inl (p.1.val,p.2,a))))

end Board

end
end Slots
