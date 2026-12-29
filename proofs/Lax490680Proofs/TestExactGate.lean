/-
The quotient table is a vector at each point. We check all its
coordinates on the same line, so the exceptional sets in the ray
argument do not acquire a factor equal to the dimension.
-/
import Lax490680Proofs.TestExactPoll
import Lax490680Proofs.CosetCertificate

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.ExactLine
open MaximumTransversals.Scalar MaximumTransversals.Scalar.Coset

variable {F A I : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype A] [Fintype I] {D : Finset F} {d : ℕ}

def Gate (a : Axes I A F) (H : Data I D) (f : Unit → A → F)
    (G : Tr I → Triple A → F) (X : Triple A) : Prop :=
  inserted a H (f ()) X = ∑ j, Z D (a.three.coord j X) * G j X

def decoded (a : Axes I A F) (d : ℕ) (f : Unit → A → F) (c : Address I D) : F :=
  predict d f (a.point c) ()

omit [Fintype A] [Fintype F] in
theorem supply (a : Axes I A F) (hw : wireDeg I D ≤ d)
    (hg : coeffDeg I D - D.card + 2 * wireDeg I D + D.card ≤ d)
    (w : Address I D → F) :
    ∃ f : Unit → A → F, (∀ j, OnLines d (f j)) ∧ ∀ H : Data I D,
      Satisfies H w → ∃ G, (∀ j, OnLines d (G j)) ∧ ∀ X, Gate a H f G X := by
  refine ⟨fun _ => a.interpolate w,fun _ => (a.interpolate_line w).le hw,?_⟩
  intro H h
  obtain ⟨G,low,eq⟩ := quotients a h
  unfold coeffDeg wireDeg at hg
  exact ⟨G,fun j => (low j).le (by omega),eq⟩

private theorem small_miss {p : F → Prop} (hp : Cost p 24) : 2*miss p < Fintype.card F := by
  have q : 0 < Fintype.card F := Fintype.card_pos
  unfold Cost at hp
  omega

theorem verify (a : Axes I A F) (H : Data I D) (f : Unit → A → F)
    (G : Tr I → Triple A → F)
    (large : 4096 ≤ Fintype.card F)
    (room : 2*(coeffDeg I D + 4*d) ≤ Fintype.card F)
    (enough : D.card ≤ d)
    (lines : Tested d f) (more : Tested d G)
    (eq : 16*miss (Gate a H f G) ≤ Fintype.card (Triple A)) :
    Satisfies H (decoded a d f) := by
  intro c
  let X := a.three.point c
  have bound : 4*d ≤ Fintype.card F := by omega
  have ht := many_rays (Gate a H f G) eq X (F := F) (by omega)
  have h₁ := (decided X.1 large bound lines).fst (A × A)
  have h₂ := ((decided X.2.1 large bound lines).fst A).snd A
  have h₃ := ((decided X.2.2 large bound lines).snd A).snd A
  have h₄ := decided X large bound more
  obtain ⟨V,ht,h₁,h₂,h₃,h₄⟩ :=
    (ht.and (h₁.and (h₂.and (h₃.and h₄)))).witness (by decide)
  obtain ⟨l,hl,el,cl⟩ := h₁
  obtain ⟨m,hm,em,cm⟩ := h₂
  obtain ⟨n,hn,en,cn⟩ := h₃
  obtain ⟨g,hg,_,cg⟩ := h₄
  have both := (as_cost8 ht).and ((as_cost4 cl).and
    ((as_cost4 cm).and ((as_cost4 cn).and (as_cost4 cg))))
  have maj := small_miss both
  have left : Small (coeffDeg I D+4*d) (fun t =>
      extend a H (X+t • V) (l () t) (m () t) (n () t)) := by
    unfold coeffDeg
    exact sm_le (extend_restricted a H (2*d) X V _ _ _ (hl ()) (hm ()) (hn ())) (by omega)
  have right : Small (coeffDeg I D+4*d)
      (fun t => ∑ j, Z D (a.three.coord j (X+t • V)) * g j t) :=
    sm_sum univ (fun j t => Z D (a.three.coord j (X+t • V)) * g j t) fun j =>
      sm_le (sm_mul (Z_lines D (a.three.coord j) X V) (hg j)) (by omega)
  have hz := sm_zero (sm_sub left right) room _ maj (by
    rintro t ⟨pass,lt,mt,nt,gt⟩
    change extend a H (X+t • V) (f () (X.1+t • V.1)) (f () (X.2.1+t • V.2.1))
      (f () (X.2.2+t • V.2.2)) = ∑ j, Z D (a.three.coord j (X+t • V)) * G j (X+t • V)
      at pass
    rw [← lt (),← mt (),← nt ()]
    exact sub_eq_zero.mpr (pass.trans (sum_congr rfl fun j _ => by rw [gt j])))
  have zero (j) : Z D (a.three.coord j X) = 0 := by
    rw [Axes.read]
    exact Z_mem (c j).property
  simp only [zero_smul,add_zero,zero,zero_mul,sum_const_zero,sub_zero,el,em,en] at hz
  rw [extend_read] at hz
  exact hz

end ShortClauses.ExactLine
