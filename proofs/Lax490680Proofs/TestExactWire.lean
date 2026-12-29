/-
A circuit of cost n gives a gate list of length at most n and at most
n private wire addresses. Constants are permitted as truth tables
ignoring both arguments. We prove extension and uniqueness of the
output directly by induction, including arbitrary sharing.
-/
import Lax490680Proofs.TestInterface

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace ShortClauses.Wiring
open Frequencies MaximumTransversals.Proximity

variable {A B : Type} {n : ℕ}

structure Net (B : Type) where
  used : Finset B
  gs : Finset (Gate B)
  closed : ∀ g ∈ gs, g.out ∈ used ∧ g.x ∈ used ∧ g.y ∈ used

namespace Net

def Model (P : Net B) (w : B → Bool) : Prop :=
  ∀ g ∈ P.gs, w g.out = g.op (w g.x) (w g.y)

structure Stable (P Q : Net B) : Prop where
  sub : P.used ⊆ Q.used
  valid : ∀ w, Q.Model w → P.Model w
  extend : ∀ w, P.Model w → ∃ v, Q.Model v ∧ ∀ i ∈ P.used, v i = w i
  cost : Q.gs.card + P.used.card ≤ Q.used.card + P.gs.card

lemma Stable.refl (P : Net B) : Stable P P :=
  ⟨Subset.rfl,fun _ h => h,fun w h => ⟨w,h,fun _ _ => rfl⟩,by omega⟩

lemma Stable.trans {P Q R : Net B} (h : Stable P Q) (g : Stable Q R) : Stable P R := by
  refine ⟨h.sub.trans g.sub,fun w e => h.valid w (g.valid w e),?_,?_⟩
  · intro w e
    obtain ⟨v,hv,ev⟩ := h.extend w e
    obtain ⟨u,hu,eu⟩ := g.extend v hv
    exact ⟨u,hu,fun i hi => (eu i (h.sub hi)).trans (ev i hi)⟩
  · have := h.cost
    have := g.cost
    omega

lemma Model.agree {P : Net B} {w v : B → Bool} (h : P.Model w)
    (e : ∀ i ∈ P.used, v i = w i) : P.Model v := by
  intro g hg
  obtain ⟨ho,hx,hy⟩ := P.closed g hg
  rw [e _ ho,e _ hx,e _ hy]
  exact h g hg

lemma spare [Fintype B] (P : Net B) (h : P.used.card < Fintype.card B) :
    ∃ i, i ∉ P.used := by
  rw [← card_univ] at h
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i,hi⟩

lemma append (P : Net B) {i x y : B} (op : Bool → Bool → Bool) (hi : i ∉ P.used)
    (hx : x ∈ insert i P.used) (hy : y ∈ insert i P.used)
    (ok : ∀ w : B → Bool, ∃ t, t = op (Function.update w i t x) (Function.update w i t y)) :
    ∃ Q : Net B, Stable P Q ∧ Q.used.card = P.used.card + 1 ∧ i ∈ Q.used ∧
      ∀ w, Q.Model w → w i = op (w x) (w y) := by
  let g : Gate B := ⟨x,y,i,op⟩
  have closed : ∀ r ∈ insert g P.gs,
      r.out ∈ insert i P.used ∧ r.x ∈ insert i P.used ∧ r.y ∈ insert i P.used := by
    intro r hr
    rcases mem_insert.mp hr with rfl|a
    · exact ⟨mem_insert_self _ _,hx,hy⟩
    · obtain ⟨ho,hu,hv⟩ := P.closed r a
      exact ⟨mem_insert_of_mem ho,mem_insert_of_mem hu,mem_insert_of_mem hv⟩
  let Q : Net B := ⟨insert i P.used, insert g P.gs,closed⟩
  have spec (w) : Q.Model w ↔ w i = op (w x) (w y) ∧ P.Model w := by
    simp only [Q,g,Model,forall_mem_insert]
  refine ⟨Q,⟨subset_insert _ _,fun w hw => ((spec w).mp hw).2,?_,?_⟩,
    card_insert_of_notMem hi,mem_insert_self _ _,fun w hw => ((spec w).mp hw).1⟩
  · intro w hw
    obtain ⟨t,ht⟩ := ok w
    have e : ∀ j ∈ P.used, Function.update w i t j = w j :=
      fun j hj => Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    exact ⟨_,(spec _).mpr ⟨by rw [Function.update_self]; exact ht,hw.agree e⟩,e⟩
  · simp only [Q,card_insert_of_notMem hi]
    have := card_insert_le g P.gs
    omega

/-- Extending an already computed prefix gives the share constructor
a reusable output address. Inputs may alias, as needed by renaming. -/
theorem compile [Fintype B] {p : (A → Bool) → Bool} {n : ℕ}
    (h : Circuit A p n) (P : Net B) (e : A → B)
    (he : ∀ i, e i ∈ P.used) (room : n + P.used.card ≤ Fintype.card B) :
    ∃ (Q : Net B) (o : B), Stable P Q ∧ Q.used.card ≤ P.used.card+n ∧ o ∈ Q.used ∧
      ∀ w, Q.Model w → ∀ x : A → Bool, (∀ i, w (e i) = x i) → w o = p x := by
  induction h generalizing P with
  | input i =>
    exact ⟨P,e i,Stable.refl _,by omega,he i,fun _ _ _ h => h i⟩
  | const b =>
    obtain ⟨o,free⟩ := P.spare (by omega)
    have mem : o ∈ insert o P.used := mem_insert_self _ _
    obtain ⟨Q,hq,cq,ho,ok⟩ := P.append (fun _ _ => b) free mem mem (fun _ => ⟨b,rfl⟩)
    exact ⟨Q,o,hq,cq.le,ho,fun w hw _ _ => ok w hw⟩
  | gate op _ _ il ir =>
    obtain ⟨Q,u,hq,cq,hu,ok₁⟩ := il P e he (by omega)
    obtain ⟨R,v,hr,cr,hv,ok₂⟩ := ir Q e (fun i => hq.sub (he i)) (by omega)
    obtain ⟨o,free⟩ := R.spare (by omega)
    have eu : u ≠ o := fun e => free (e ▸ hr.sub hu)
    have ev : v ≠ o := fun e => free (e ▸ hv)
    obtain ⟨S,hs,cs,ho,ok⟩ := R.append op free
      (mem_insert_of_mem (hr.sub hu)) (mem_insert_of_mem hv) (fun w =>
        ⟨op (w u) (w v),by rw [Function.update_of_ne eu,Function.update_of_ne ev]⟩)
    refine ⟨S,o,(hq.trans hr).trans hs,by omega,ho,?_⟩
    intro w hw x hx
    have wr := hs.valid w hw
    rw [ok w hw,ok₁ w (hr.valid w wr) x hx,ok₂ w wr x hx]
  | rename f _ ih =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := ih P (fun i => e (f i)) (fun i => he (f i)) room
    exact ⟨Q,o,hq,cq,ho,fun w hw x hx => ok w hw (fun i => x (f i)) (fun i => hx (f i))⟩
  | @share A f g m n _ _ ia ib =>
    obtain ⟨Q,u,hq,cq,hu,ok₁⟩ := ia P e he (by omega)
    let e' := fun i : Option A => Option.elim i u e
    have he' : ∀ i, e' i ∈ Q.used := by
      rintro (_|i)
      · exact hu
      · exact hq.sub (he i)
    obtain ⟨R,o,hr,cr,ho,ok₂⟩ := ib Q e' he' (by omega)
    refine ⟨R,o,hq.trans hr,by omega,ho,?_⟩
    intro w hw x hx
    apply ok₂ w hw (fun i => Option.elim i (f x) x)
    rintro (_|i)
    · exact ok₁ w (hr.valid w hw) x hx
    · exact hx i
  | weaken _ _ ih =>
    obtain ⟨Q,o,hq,cq,ho,ok⟩ := ih P e he (by omega)
    exact ⟨Q,o,hq,by omega,ho,ok⟩

end Net
end ShortClauses.Wiring
