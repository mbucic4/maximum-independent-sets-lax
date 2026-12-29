/-
A field symbol is stored in one-hot notation. A malformed column
denotes zero. The decoder and any fixed ternary operation on symbols
have bounded-depth formulas with fan-in at most the field size.
-/
import Lax490680Proofs.TestFormula

namespace Lax490680Proofs

open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open Formula

variable {F A : Type} [Zero F] [Fintype F] {n d : ℕ}

def Named (r : F → Bool) (x : F) : Prop := ∀ i, r i = true ↔ x = i

def read (r : F → Bool) : F :=
  if h : ∃ x, Named r x then h.choose else 0

def code (x i : F) : Bool := decide (x = i)

theorem read_named {r : F → Bool} {x : F} (h : Named r x) : read r = x := by
  have ex : ∃ y, Named r y := ⟨_,h⟩
  rw [read,dif_pos ex]
  exact (ex.choose_spec x).mp ((h x).mpr rfl)

theorem read_code (x : F) : read (code x) = x :=
  read_named (fun i => by simp [code])

private theorem read_iff (r : F → Bool) (x : F) :
    read r = x ↔ Named r x ∨ (¬(∃ y, Named r y) ∧ x = 0) := by
  by_cases h : ∃ y, Named r y
  · rw [read,dif_pos h]
    constructor
    · rintro rfl
      exact .inl h.choose_spec
    · rintro (hx|hn)
      · exact (h.choose_spec x).mp ((hx x).mpr rfl)
      · exact (hn.1 h).elim
  · have hx : ¬Named r x := fun a => h ⟨x,a⟩
    simp [read,h,hx,eq_comm]

def Symbol (n d : ℕ) (f : (A → Bool) → F) : Prop :=
  ∀ z, Small n d (fun m => f m = z)

omit [Zero F] in
private theorem named (hn : 2 ≤ n) (hf : Fintype.card F ≤ n) (v : F → A) (z : F) :
    Small n (d+2) (fun m => Named (fun i => m (v i)) z) := by
  apply Formula.all hn hf
  intro i
  exact pair hn Iff (atom hn (v i)) (fixed hn (z = i))

theorem entry (hn : 2 ≤ n) (hf : Fintype.card F ≤ n) (v : F → A) :
    Symbol n (d+4) (fun m => read (fun i => m (v i))) := by
  intro z
  simp only [read_iff]
  apply pair hn (fun a b => a ∨ (¬b ∧ z = 0))
  · exact named (d := d+1) hn hf v z
  · apply Formula.any hn hf
    exact fun i => named hn hf v i

omit [Zero F] in
theorem operate (hn : 2 ≤ n) (hf : Fintype.card F ≤ n)
    (op : F → F → F → F) {f g h : (A → Bool) → F}
    (sf : Symbol n d f) (sg : Symbol n d g) (sh : Symbol n d h) :
    Symbol n (d+6) (fun m => op (f m) (g m) (h m)) := by
  intro z
  have key (m) : op (f m) (g m) (h m) = z ↔
      ∃ x y u : F, f m = x ∧ g m = y ∧ h m = u ∧ op x y u = z := by simp
  simp only [key]
  apply Formula.any hn hf
  intro x
  apply Formula.any hn hf
  intro y
  apply Formula.any hn hf
  intro u
  have lift {f : (A → Bool) → F} (a : Symbol n d f) (i : F) :
      Small n (d+1) (fun m => f m = i) := by
    simpa only [and_self] using pair hn And (a i) (a i)
  have lift' : Small n (d+2) (fun m => f m = x) := by
    simpa only [and_self] using pair hn And (lift sf x) (lift sf x)
  exact pair hn And lift' (pair hn And (lift sg y) (pair hn And (sh u) (fixed hn _)))

omit [Zero F] in
theorem agree (hn : 2 ≤ n) (hf : Fintype.card F ≤ n)
    {f g : (A → Bool) → F} (sf : Symbol n d f) (sg : Symbol n d g) :
    Small n (d+2) (fun m => f m = g m) := by
  have key (m) : f m = g m ↔ ∃ z, f m = z ∧ g m = z := by simp [eq_comm]
  simp only [key]
  apply Formula.any hn hf
  intro z
  exact pair hn And (sf z) (sg z)

end ShortClauses.ExactLine
