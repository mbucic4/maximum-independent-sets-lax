import Lax490680Proofs.SlotSimple

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested

/-- Each physical list has one or two names, with the same piece indices. -/
structure Directory (S C T N : Type) [Fintype C] where
  holder : S → C → T → Prop
  tags : T → Finset N
  request : S → Finset C → Finset N
  sparse : ∀ t, (tags t).card ≤ 2
  covers : ∀ s J t, (∃ n ∈ tags t, n ∈ request s J) ↔ ¬∃ c ∈ J, holder s c t

namespace Directory
variable {S C T N I R : Type} [Fintype C] {k cost : ℕ}
    (p : Directory S C T N) (b : Roster C R Unit) (g : Quota C)
    (m : Marking R N I k cost)

def data : RecordData S C R (T × I) (Option (N × I)) where
  group := g.group
  high := g.high
  low := g.low
  ownRow := b.row
  ok r u := ∀ z, u = some z → z.2 ∈ m.mark r z.1
  touches _ u z := ∃ n ∈ p.tags z.1, u = some (n,z.2)
  owner s c z := p.holder s c z.1
  on _ u := ∃ z, u = some z

local notation "W" => Record (p.data b g m)

def mask (c : C) (t : T) (i : I) : Prop :=
  ∃ r, b.row c = some r ∧ ∃ n ∈ p.tags t, i ∈ m.mark r n

def part (w : W) (c : C) (t : T) (i : I) : Prop :=
  ∃ r, b.row c = some r ∧ ∃ n ∈ p.tags t, w.job r = some (n,i)

theorem totals (w : W) : g.admissible w.kept := ⟨w.upper,w.lower⟩

theorem intact (w : W) {c : C} (h : w.active c) : b.sender c ∧ c ∈ w.kept := by
  obtain ⟨r,hr,u⟩ := h
  exact ⟨⟨r,hr⟩,w.intact r u _ hr⟩

theorem assigns (w : W) {c : C} {t : T} {i : I} (h : p.part b g m w c t i) :
    w.active c ∧ p.mask b m c t i := by
  obtain ⟨r,hr,n,hn,hi⟩ := h
  exact ⟨⟨r,hr,_,hi⟩,r,hr,n,hn,w.valid r (n,i) hi⟩

theorem covered (w : W) (t : T) (i : I) :
    (∃ c ∈ w.kept, p.holder w.schedule c t) ∨ ∃ c, p.part b g m w c t i := by
  rcases w.cover (t,i) with h|⟨r,n,hn,he⟩
  · exact .inl h
  · exact .inr ⟨b.e (r,()),r,b.owner _ _,n,hn,he⟩

theorem unique (w : W) (c : C) :
    (∃ n i, ∀ t j, p.part b g m w c t j → n ∈ p.tags t ∧ j = i) ∨
    ∀ t j, ¬p.part b g m w c t j := by
  by_cases some : ∃ t j, p.part b g m w c t j
  · obtain ⟨t,j,r,hr,n,_,hi⟩ := some
    left
    refine ⟨n,j,?_⟩
    rintro u a ⟨s,hs,d,hd,he⟩
    obtain rfl : r = s := Option.some.inj (hr.symm.trans hs)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans he))
    exact ⟨hd,rfl⟩
  · exact .inr fun t j u => some ⟨t,j,u⟩

def light (w : W) := ∀ t, (∃ c ∈ w.kept, p.holder w.schedule c t) →
    ∃ E : Finset I, E.card ≤ 2*cost ∧
      ∀ c, w.active c → ∀ i, p.mask b m c t i → i ∈ E

theorem provide (s : S) (J : Finset C) (hj : g.admissible J) (hk : 2*g.h ≤ k)
    (size : (p.request s J).card ≤ k) :
    ∃ w : W, w.schedule = s ∧ w.kept = J ∧ p.light b g m w := by
  obtain ⟨job,info,cov,light⟩ := m.assign _ ((b.loss hj).trans hk) _ size
  let w : W := {
    schedule := s
    kept := J
    job := job
    upper := hj.1
    lower := hj.2
    valid := fun r z h => (info r z h).1
    cover := by
      intro z
      by_cases good : ∃ c ∈ J, p.holder s c z.1
      · exact .inl good
      obtain ⟨n,hn,h⟩ := (p.covers s J z.1).mpr good
      obtain ⟨r,hr⟩ := cov n h z.2
      exact .inr ⟨r,n,hn,hr⟩
    intact := by
      rintro r ⟨z,h⟩ c hr
      exact b.intact (info r z h).2 hr
  }
  refine ⟨w,rfl,rfl,?_⟩
  intro t owned
  have avail (n : N) (hn : n ∈ p.tags t) := light n
    (fun h => (p.covers s J t).mp ⟨n,hn,h⟩ owned)
  choose E few ok using avail
  let U := (p.tags t).attach.biUnion fun n => E n.val n.property
  refine ⟨U,card_biUnion_le.trans ?_,?_⟩
  · calc
      _ ≤ ∑ _n ∈ (p.tags t).attach, cost := sum_le_sum fun _ _ => few _ _
      _ ≤ 2 * cost := by
        rw [sum_const,smul_eq_mul,card_attach]
        exact Nat.mul_le_mul_right _ (p.sparse _)
  · rintro c ⟨r,hr,z,hj⟩ i ⟨a,ha,n,hn,hm⟩
    change b.row c = some r at hr
    obtain rfl : r = a := Option.some.inj (hr.symm.trans ha)
    exact mem_biUnion.mpr ⟨⟨n,hn⟩,mem_attach _ _,ok n hn r z hj hm⟩

end Directory
end Slots
end
