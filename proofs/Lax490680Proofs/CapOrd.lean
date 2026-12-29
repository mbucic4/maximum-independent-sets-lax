import Lax490680Proofs.CapStack

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

open Board
variable {C W D A Y : Type} {V : C → Prop} {s L t M price gap lim : ℕ}
    {col : A → Y} {bad : Finset A → Prop} [Fintype C] [Fintype D] [Fintype A]
namespace Inner
variable (R : Inner C W D A V s L t M price) (base : Stock A Y col s L bad)
    (large : Fintype.card A ≤ 3*(s-1)) (b : Bool)

def alarm (V : C → Prop) (bad : Finset A → Prop) (E : Finset (Growth V D A)) :
    Finset (Latent V D ⊕ Gate V D A) :=
  univ.filter fun p => match p with
    | .inl x => bad (univ.filter fun a => Sum.inl (x,a) ∈ E)
    | .inr z => Sum.inr z ∈ E

theorem clear (E : Finset (Growth V D A)) (ok : ¬faulty V D M bad E) :
    ¬exposed V D M bad (alarm V bad E) := by
  apply not_lt.mpr
  apply le_trans _ (Nat.le_of_not_gt ok)
  apply card_le_card
  intro c hc
  simp only [mem_filter,mem_univ,true_and] at hc ⊢
  obtain ⟨d,h⟩ := hc
  refine ⟨d,?_⟩
  split at h
  next v =>
    obtain ⟨l,hl⟩ := h
    refine ⟨l,?_⟩
    have eq : subLoss V E c d l = exLoss V (alarm V bad E) ⟨c,v⟩ d l := by
      ext a
      simp [project,v,alarm]
    rw [eq]; exact hl
  next v =>
    refine ⟨none,?_⟩
    have eq : subLoss V E c d none =
        univ.filter (fun a => Sum.inl ((⟨c,v⟩,d),a) ∈ E) := by
      ext a
      simp [project,v]
    rw [eq]; exact (mem_filter.mp h).2

theorem stockOf (F : Frame A Y (Latent V D) (Gate V D A) col (colour col) s L t)
    (base : Stock A Y col s L bad)
    (good : ∀ E, ¬exposed V D M bad E → F.reserves E M)
    (E : Finset (Growth V D A)) (ok : ¬faulty V D M bad E)
    (U : Finset (Growth V D A)) (small : U.card ≤ 2*M) :
    ∃ J : Finset (Growth V D A), (F.materialize base).IsIndepSet (↑J : Set (Growth V D A)) ∧
      J.card = t ∧ ∀ x ∈ J, x ∉ E ∧ x ∉ U := by
  obtain ⟨I,Q,h,av,unt⟩ := good _ (clear E ok) U small
  have aux (p : Latent V D) : ∃ J : Finset A, Safe (base.graph false) J ∧
      J.card = (if p ∈ Q then s else 0) ∧ (∀ a ∈ J, Sum.inl (p,a) ∉ E ∧ Sum.inl (p,a) ∉ U) ∧
      (∀ a ∈ J, ∀ x ∈ I, ¬F.touch x p a) := by
    by_cases hp : p ∈ Q
    · obtain ⟨N,hn,ne⟩ := h.width p hp
      have alive : ¬bad (univ.filter (fun a => Sum.inl (p,a) ∈ E)) :=
        fun e => h.exists_slot p hp (by simp [alarm,e])
      obtain ⟨J,safe,sz,clean⟩ := base.sturdy false _ alive N (by omega)
      exact ⟨J,safe_of_ind safe,by rw [if_pos hp]; exact sz,
        fun a ha => ⟨fun e => (clean _ ha).1 (mem_filter.mpr ⟨mem_univ _,e⟩),unt _ hp a⟩,
        fun a ha x hx e => (clean _ ha).2 (ne _ hx _ e)⟩
    · exact ⟨∅,by simp [Safe,hp]⟩
  choose D' safe size clean avoid using aux
  refine ⟨Gather.merge I D',Safe.ind ?_,?_,?_⟩
  · rintro (⟨p,a⟩|x) hx (⟨q,d⟩|y) hy e
    · obtain ⟨rfl,adj⟩ := e
      exact safe _ _ (Gather.mem_left.mp hx) _ (Gather.mem_left.mp hy) adj
    · exact avoid p a (Gather.mem_left.mp hx) y (Gather.mem_right.mp hy) e
    · exact avoid q d (Gather.mem_left.mp hy) x (Gather.mem_right.mp hx) e
    · exact h.safe _ (Gather.mem_right.mp hx) _ (Gather.mem_right.mp hy) e
  · rw [Gather.count]
    simpa [size] using h.size
  · rintro (⟨p,a⟩|x) hx
    · exact clean p a (Gather.mem_left.mp hx)
    · exact ⟨fun e => h.clean _ (Gather.mem_right.mp hx)
        (by simp [alarm,e]),av _ (Gather.mem_right.mp hx)⟩

end Inner

end
end Slots
