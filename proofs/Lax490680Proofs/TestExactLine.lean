/-
Full-line interpolation for vector-valued tables. A simultaneously
good set of columns gives the same exceptional parameters for every
coordinate, independently of the output dimension.
-/
import Lax490680Proofs.CosetAxes

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A J : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    {d : ℕ}

def Pass (d : ℕ) (W : J → A → F) (z : A × A) : Prop :=
  ∀ j, Small d (fun t : F => W j (z.1+t • z.2))

def Approx (d : ℕ) (W : J → A → F) (x : A) (p : J → F) (u : A) : Prop :=
  ∃ g : J → F → F, (∀ j, Small (2*d) (g j)) ∧ (∀ j, g j 0 = p j) ∧
    16*miss (fun t : F => ∀ j, W j (x+t • u) = g j t) ≤ Fintype.card F

def Rows (d : ℕ) (W : J → A → F) (x u v : A) : Prop :=
  16*miss (fun t : F => Pass d W (x+t • v,u)) ≤ Fintype.card F

def Joint (d : ℕ) (W : J → A → F) (x u z : A) : Prop :=
  ∃ p, Approx d W x p u ∧ Approx d W x p z

private theorem ident {f g : F → F} (a : Small d f) (b : Small d g)
    {T : Finset F} (count : T.card = d+1) (e : ∀ t ∈ T, f t = g t) :
    f = g := by
  obtain ⟨p,hp,value⟩ := sm_sub a b
  by_cases hz : p = 0
  · funext t
    apply sub_eq_zero.mp
    exact (value t).symm.trans (by rw [hz,Polynomial.eval_zero])
  · have sub : T ⊆ p.roots.toFinset := by
      intro t ht
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr
        ((value t).trans (sub_eq_zero.mpr (e t ht))))
    have := (card_le_card sub).trans
      (p.roots.toFinset_card_le.trans (Polynomial.card_roots' p))
    omega

omit [Fintype F] in
theorem basis {T : Finset F} (count : T.card = d+1) (i : T) :
    Small d (fun t => pick T i t) := by
  simpa [count] using pick_lines i (LinearMap.id : F →ₗ[F] F) 0 1

/-- Each column agreeing with the d+1 rows extends uniquely. -/
theorem interpolate {T : Finset F} (count : T.card = d+1)
    (f : F → F) (hf : Small d f) (t : F) :
    f t = ∑ i : T, pick T i t * f i := by
  let g (t : F) := ∑ i : T, pick T i t * f i
  have sm : Small d g := by
    refine sm_sum (univ : Finset T) (fun i t => pick T i t * f i) fun i => ?_
    exact sm_le (sm_mul (basis count i) (sm_const (f i) 0)) (by omega)
  apply congrFun (ident hf sm count _) t
  intro u hu
  let z : T := ⟨u,hu⟩
  change f z = ∑ i : T, pick T i z * f i
  simp [pick_eval]

theorem unique {W : J → A → F} {x u : A} {p q : J → F}
    (room : 4*d ≤ Fintype.card F)
    (a : Approx d W x p u) (b : Approx d W x q u) : p = q := by
  obtain ⟨f,sf,ef,hf⟩ := a
  obtain ⟨g,sg,eg,hg⟩ := b
  have ne : 0 < Fintype.card F := Fintype.card_pos
  funext j
  rw [← ef j,← eg j]
  apply sub_eq_zero.mp
  apply sm_zero (sm_sub (sf j) (sg j)) (by omega)
    (fun t => (∀ i, W i (x+t • u) = f i t) ∧ (∀ i, W i (x+t • u) = g i t))
  · apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (miss_and _ _))
    omega
  · rintro t ⟨ht,hu⟩
    rw [← ht j,← hu j,sub_self]

/-- The two approximating lines pass through one common vector at zero. -/
theorem plane {W : J → A → F} {x u v : A} (room : 4*d ≤ Fintype.card F)
    (rows : Rows d W x u v) (cols : Rows d W x v u) : Joint d W x u (u+v) := by
  let good (t : F) := Pass d W (x+t • v,u)
  have size : d+1 ≤ (univ.filter good).card := by
    have parts : (univ.filter good).card + miss good = Fintype.card F :=
      (card_filter_add_card_filter_not good).trans card_univ
    have pos : 0 < Fintype.card F := Fintype.card_pos
    change 16*miss good ≤ Fintype.card F at rows
    omega
  obtain ⟨T,sub,count⟩ := exists_subset_card_eq size
  let P (j : J) (s t : F) := ∑ i : T, pick T i t * W j (x+i.val • v+s • u)
  have row (i : T) (j : J) : Small d (fun s : F => W j (x+i.val • v+s • u)) :=
    (mem_filter.mp (sub i.property)).2 j
  have column (s : F) (hs : Pass d W (x+s • u,v)) (t : F) (j : J) :
      W j (x+s • u+t • v) = P j s t := by
    apply (interpolate count (fun t : F => W j (x+s • u+t • v)) (hs j) t).trans
    unfold P
    exact sum_congr rfl fun _ _ => by rw [add_right_comm x]
  refine ⟨fun j => P j 0 0, ?_, ?_⟩
  · refine ⟨fun j s => P j s 0, fun j => ?_, fun _ => rfl, ?_⟩
    · exact sm_sum (univ : Finset T) (fun i s => pick T i 0 * W j (x+i.val • v+s • u))
        fun i => sm_le (sm_mul (sm_const _ 0) (row i j)) (by omega)
    · apply le_trans _ cols
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp ht).2 (fun j => ?_)⟩
      simpa only [zero_smul,add_zero] using column t h 0 j
  · refine ⟨fun j s => P j s s, fun j => ?_, fun _ => rfl, ?_⟩
    · exact sm_sum (univ : Finset T) (fun i s => pick T i s * W j (x+i.val • v+s • u))
        fun i => sm_le (sm_mul (basis count i) (row i j)) (by omega)
    · apply le_trans _ cols
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro t ht
      refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp ht).2 (fun j => ?_)⟩
      simpa only [smul_add,add_assoc] using column t h t j

end ShortClauses.ExactLine
