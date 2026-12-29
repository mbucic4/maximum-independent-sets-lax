/-
An independent bundle of growing frames, used only at a terminal step.
-/
import Lax490680Proofs.VolGather

namespace Lax490680Proofs

namespace Slots.Frame
open Finset Gather
open scoped Classical
noncomputable section

variable {A Y P X : Type} [Fintype A] [Fintype P]
  {col : A → Y} {ty : X → Y} {s L k : ℕ}
  {I : Type} [Fintype I] [Fintype X] {f : I → ℕ}
  (F : ∀ i:I, Frame A Y P X col ty s L (f i)) (size : ∑ i, f i = k)

def slice (E : Finset ((I×P) ⊕ (I×X))) (i : I) : Finset (P⊕X) :=
  univ.filter (fun y => Sum.map (Prod.mk i) (Prod.mk i) y ∈ E)

def bundle (size : ∑ i, f i = k) : Frame A Y (I×P) (I×X) col (ty ∘ Prod.snd) s L k where
  graph := {
    Adj := fun ix jy => ix.1 = jy.1 ∧ (F ix.1).graph.Adj ix.2 jy.2
    symm := by
      constructor
      rintro ⟨i,x⟩ ⟨j,y⟩ ⟨h,e⟩
      change i = j at h
      subst j
      exact ⟨rfl,e.symm⟩
    loopless := by constructor; exact fun _ e => e.2.ne rfl
  }
  touch := fun ix jp a => ix.1 = jp.1 ∧ (F ix.1).touch ix.2 jp.2 a
  proper := fun ix _ h => (F ix.1).proper _ _ h.2
  colored := fun ix _ _ h => (F ix.1).colored _ _ _ h.2
  upper := by
    intro J ok w small cap zero
    let D (i : I) := univ.filter (fun x => (i,x) ∈ J)
    have eq : J = pack D := by ext ⟨i,x⟩; simp [D]
    rw [eq] at ok zero ⊢
    rw [pack_count,Fintype.sum_prod_type,← sum_add_distrib,← size]
    apply sum_le_sum
    intro i _
    exact (F i).upper (D i)
      (fun x hx y hy e => ok (i,x) (pack_mem.mpr hx) (i,y) (pack_mem.mpr hy) ⟨rfl,e⟩)
      (fun p => w (i,p)) (fun p => small (i,p)) (fun p => cap (i,p))
      (fun x hx p a e => zero (i,x) (pack_mem.mpr hx) (i,p) a ⟨rfl,e⟩)

theorem bundle_success (E : Finset ((I×P)⊕(I×X)))
    (ok : ∀ i, (F i).success (slice E i)) : (bundle F size).success E := by
  choose D U h using ok
  refine ⟨pack D,pack U,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy ⟨e,adj⟩
    change i = j at e
    subst j
    exact (h i).safe x (pack_mem.mp hx) y (pack_mem.mp hy) adj
  · rw [pack_count,pack_count,sum_mul,← sum_add_distrib,← size]
    exact sum_congr rfl fun i _ => (h i).size
  · rintro ⟨i,x⟩ hx he
    exact (h i).clean x (pack_mem.mp hx) (mem_filter.mpr ⟨mem_univ _,he⟩)
  · rintro ⟨i,p⟩ hp he
    exact (h i).exists_slot p (pack_mem.mp hp) (mem_filter.mpr ⟨mem_univ _,he⟩)
  · rintro ⟨i,p⟩ hp
    obtain ⟨M,few,cover⟩ := (h i).width p (pack_mem.mp hp)
    refine ⟨M,few,?_⟩
    rintro ⟨j,x⟩ hx a ⟨e,g⟩
    change j = i at e
    subst j
    exact cover x (pack_mem.mp hx) a g

end
end Slots.Frame
