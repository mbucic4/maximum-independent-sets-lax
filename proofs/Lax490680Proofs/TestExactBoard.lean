/-
The complete table is finite. Every predicate sees the same first
summand, including the shared wire-value table. Each predicate also
gets quotient and trace entries. A tape chooses two lines and a point.
-/
import Lax490680Proofs.TestExactTrial

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A C I J : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype I] {D T : Finset F} {d n : ℕ}

abbrev Sheet (J A : Type) {F : Type} (T : Finset F) :=
  (J × A) ⊕ ((A × A) × J × F × Steps T)

abbrev Vault (C I A : Type) [Fintype I] {F : Type} (T : Finset F) :=
  Sheet Unit A T ⊕ (C × (Sheet (Tr I) (Triple A) T ⊕ (Triple A × Steps (Tr I))))

abbrev Tape (A : Type) :=
  (A × A) × (Triple A × Triple A) × Triple A

def packet (T : Finset F) (W : J → A → F) : Sheet J A T → F :=
  Sum.elim (fun p => W p.1 p.2)
    (fun p => trial T W p.1 p.2.1 p.2.2.1 p.2.2.2)

def publish (a : Axes I A F) (T D : Finset F) (f : Unit → A → F)
    (G : C → Tr I → Triple A → F) : Vault C I A T → F :=
  Sum.elim (packet T f) fun p =>
    Sum.elim (packet T (G p.1)) (fun s => bill a D (G p.1) s.1 s.2) p.2

def main (v : Vault C I A T → F) (j : Unit) (x : A) := v (.inl (.inl (j,x)))

def rows (v : Vault C I A T → F) : Transcript Unit A T :=
  fun z j t i => v (.inl (.inr (z,j,t,i)))

def quot (v : Vault C I A T → F) (c : C) (j : Tr I) (x : Triple A) :=
  v (.inr (c,.inl (.inl (j,x))))

def cols (v : Vault C I A T → F) (c : C) : Transcript (Tr I) (Triple A) T :=
  fun z j t i => v (.inr (c,.inl (.inr (z,j,t,i))))

def sums (v : Vault C I A T → F) (c : C) : Receipt I A F :=
  fun X i => v (.inr (c,.inr (X,i)))

def Ticket (a : Axes I A F) (H : C → Data I D)
    (v : Vault C I A T → F) (c : C) (p : Tape A) : Prop :=
  Audit T (main v) (rows v) p.1 ∧ Audit T (quot v c) (cols v c) p.2.1 ∧
  Confirm a (H c) (main v) (quot v c) (sums v c) p.2.2

def entries {K : Type} (x : K × F → Bool) (k : K) := read (fun i => x (k,i))

theorem write_read {K : Type} (v : K → F) : ∃ x, entries x = v :=
  ⟨fun p => code (v p.1) p.2,funext fun k => read_code (v k)⟩

theorem ticket_small (a : Axes I A F) (H : C → Data I D) (T : Finset F)
    (hn : 2 ≤ n) (hf : Fintype.card F ≤ n) (hj : Fintype.card (Tr I) ≤ n)
    (c : C) (p : Tape A) :
    Formula.Small n 19 (fun x : Vault C I A T × F → Bool => Ticket a H (entries x) c p) := by
  have e (k : Vault C I A T) (l : ℕ) :
      Symbol n (l+4) (fun x => entries x k) := entry hn hf (fun i => (k,i))
  apply Formula.pair hn And
  · exact audit_small (k := 1) hn hf (show Fintype.card Unit ≤ n by simp; omega)
      (fun x => main (entries x)) (fun x => rows (entries x))
      (fun j z => e (.inl (.inl (j,z)))) (fun z j t i => e (.inl (.inr (z,j,t,i)))) p.1
  apply Formula.pair hn And
  · exact audit_small (k := 0) hn hf hj (fun x => quot (entries x) c)
      (fun x => cols (entries x) c)
      (fun j z => e (.inr (c,.inl (.inl (j,z)))))
      (fun z j t i => e (.inr (c,.inl (.inr (z,j,t,i))))) p.2.1
  · exact confirm_small (k := 2) a (H c) hn hf hj (fun x => main (entries x))
      (fun x => quot (entries x) c) (fun x => sums (entries x) c)
      (fun j z => e (.inl (.inl (j,z)))) (fun j z => e (.inr (c,.inl (.inl (j,z)))))
      (fun X i => e (.inr (c,.inr (X,i)))) p.2.2

theorem ticket_honest (a : Axes I A F) (H : C → Data I D) (count : T.card = d+1)
    (hw : wireDeg I D ≤ d) (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (w : Address I D → F) :
    ∃ x : Vault C I A T × F → Bool, ∀ c, Satisfies (H c) w → ∀ p,
      Ticket a H (entries x) c p := by
  obtain ⟨f,small,make⟩ := supply a hw hg w
  have aux (c) : ∃ G, Satisfies (H c) w →
      (∀ j, OnLines d (G j)) ∧ ∀ X, Gate a (H c) f G X := by
    by_cases h : Satisfies (H c) w
    · obtain ⟨G,sg,eq⟩ := make (H c) h
      exact ⟨G,fun _ => ⟨sg,eq⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => (h h').elim⟩
  choose G sg using aux
  obtain ⟨x,eq⟩ := write_read (publish a T D f G)
  refine ⟨x,?_⟩
  intro c hc p
  rw [eq]
  obtain ⟨low,ok⟩ := sg c hc
  exact ⟨trial_ok count p.1 (W := f) fun j => small j _ _,
    trial_ok count p.2.1 (W := G c) fun j => low j _ _,bill_ok (ok _)⟩

end ShortClauses.ExactLine
