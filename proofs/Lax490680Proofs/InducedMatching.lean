import Lax490680Proofs.Layout
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace Lax490680Proofs

/-!
## Exact induced matchings by excluding a small fraction of sources

With r copies of the four-bin step, use the forced location and the
word of original bin numbers as the address. Any collision with a
foreign address requires all r of the receiver's bin numbers to
belong to {0, 1}. These exceptional sources occupy exactly a fraction
2^(-r). Off this set the matching has no interference at either end.
-/

open Finset
open scoped Classical
noncomputable section

namespace Nested.Induced

abbrev Word (r : ℕ) := Fin r → ZMod 4

variable {S X Z : Type} {r : ℕ}

def Bad (w : Word r) : Prop := ∀ i, w i = 0 ∨ w i = 1

/-- All addresses of a schedule fill the zero fibre times the whole
word space. Foreign contacts have a fixed exceptional source set
depending only on the receiving schedule. -/
structure Plan (S X : Type) (r : ℕ) where
  bin : S → X → Word r
  move : S → X → X
  zero : ∀ s x, bin s (move s x) = 0
  inj : ∀ s, Function.Injective (fun x => (move s x, bin s x))
  onto : ∀ s y w, bin s y = 0 → ∃ x, move s x = y ∧ bin s x = w
  meet : ∀ s t, s ≠ t → ∀ x, bin s (move t x) = 0 → Bad (bin s x)

namespace Plan
variable (P : Plan S X r)

def addr (s : S) (x : X) : X × Word r := (P.move s x, P.bin s x)

def live (s : S) (x : X) : Prop := ¬Bad (P.bin s x)

def used (s : S) (a : X × Word r) : Prop := P.bin s a.1 = 0 ∧ ¬Bad a.2

theorem unique (s t : S) (x y : X) (good : P.live s x)
    (same : P.addr t x = P.addr s y) : t = s ∧ x = y := by
  have eq : t = s := by
    by_contra h
    apply good
    apply P.meet s t (Ne.symm h)
    rw [show P.move t x = P.move s y from congrArg Prod.fst same]
    exact P.zero s y
  subst t
  exact ⟨rfl,P.inj s same⟩

/-- Replicate a layout at fixed secondary indices. -/
def repeatAt (Z : Type) : Plan S (X × Z) r where
  bin s x := P.bin s x.1
  move s x := (P.move s x.1,x.2)
  zero s x := P.zero s x.1
  inj := by
    rintro s ⟨x,a⟩ ⟨y,b⟩ eq
    obtain ⟨e,old⟩ := Prod.mk.inj eq
    obtain ⟨next,lab⟩ := Prod.mk.inj e
    exact Prod.ext (P.inj s (Prod.ext next old)) lab
  onto := by
    rintro s ⟨y,a⟩ w h
    obtain ⟨x,e,b⟩ := P.onto s y w h
    exact ⟨(x,a),Prod.ext e rfl,b⟩
  meet s t ne x := P.meet s t ne x.1

def allEquiv (s : S) :
    X ≃ {x : X // P.bin s x = 0} × Word r :=
  Equiv.ofBijective (fun x => (⟨P.move s x,P.zero s x⟩,P.bin s x)) (by
    constructor
    · intro x y he
      apply P.inj s
      have he' := congrArg Prod.snd he
      exact Prod.ext (congrArg (fun z => z.1.val) he) he'
    · rintro ⟨⟨y,h⟩,w⟩
      obtain ⟨x,e,b⟩ := P.onto s y w h
      exact ⟨x,Prod.ext (Subtype.ext e) b⟩)

def badEquiv (s : S) :
    {x : X // Bad (P.bin s x)} ≃ {x : X // P.bin s x = 0} × {w : Word r // Bad w} :=
  Equiv.ofBijective
    (fun x => (⟨P.move s x.val,P.zero s x.val⟩,⟨P.bin s x.val,x.property⟩)) (by
      constructor
      · intro x y he
        apply Subtype.ext
        apply P.inj s
        exact Prod.ext (congrArg (fun z => z.1.val) he) (congrArg (fun z => z.2.val) he)
      · rintro ⟨⟨y,h⟩,⟨w,ok⟩⟩
        obtain ⟨x,e,b⟩ := P.onto s y w h
        exact ⟨⟨x,b.symm ▸ ok⟩,Prod.ext (Subtype.ext e) (Subtype.ext b)⟩)

def binary (r : ℕ) : (Fin r → Bool) ≃ {w : Word r // Bad w} :=
  Equiv.ofBijective (fun f => ⟨fun i => if f i then 1 else 0,
    fun i => by cases h : f i <;> simp [h]⟩) (by
      have z : (0 : ZMod 4) ≠ 1 := by decide
      constructor
      · intro f g he
        funext i
        have h := congrFun (congrArg Subtype.val he) i
        dsimp only at h
        cases e : f i <;> cases b : g i <;> simp [e,b,z,z.symm] at h ⊢
      · rintro ⟨w,h⟩
        refine ⟨fun i => decide (w i = 1), Subtype.ext ?_⟩
        funext i
        rcases h i with a|a <;> simp [a,z])

lemma card_word (r : ℕ) : Fintype.card (Word r) = 4^r := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

lemma card_binary (r : ℕ) : Fintype.card {w : Word r // Bad w} = 2^r := by
  rw [← Fintype.card_congr (binary r),Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

variable [Fintype X]

theorem card_zero (s : S) :
    Fintype.card {x : X // P.bin s x = 0} * 4^r = Fintype.card X := by
  have eq := Fintype.card_congr (P.allEquiv s)
  rw [Fintype.card_prod,card_word] at eq
  exact eq.symm

theorem card_bad (s : S) :
    Fintype.card {x : X // Bad (P.bin s x)} * 2^r = Fintype.card X := by
  rw [Fintype.card_congr (P.badEquiv s),Fintype.card_prod,card_binary,mul_assoc,
      ← mul_pow,show (2:ℕ)*2 = 4 by decide,P.card_zero s]

theorem losses (s : S) :
    (univ.filter fun x => ¬P.live s x).card * 2^r = Fintype.card X := by
  simpa only [Fintype.card_subtype,live,not_not] using P.card_bad s

end Plan
end Nested.Induced
end
