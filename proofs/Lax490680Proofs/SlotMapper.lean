import Lax490680Proofs.SlotTickets
import Lax490680Proofs.CapPlans

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots

variable {S C T N I R D A Z : Type} [Fintype C] {k cost price L target : ℕ}

structure Mapper (p : Directory S C T N) (D A Z I : Type)
    [Fintype D] [Fintype A] [Fintype Z] (price : ℕ) where
  tile : Location C D A Z → T
  piece : Location C D A Z → I
  root : C → T
  addr : A ↪ I
  core : ∀ c d a, tile (.inl (c,d,a)) = root c
  place : ∀ c d a, piece (.inl (c,d,a)) = addr a
  fixed : ∀ s c d, p.holder s c (root d) ↔ c = d
  size : ∀ n : N, ∀ i : I, ∃ E : Finset (Location C D A Z), E.card ≤ price ∧
    ∀ z, n ∈ p.tags (tile z) → piece z = i → z ∈ E

namespace Mapper
open Nested

variable [Fintype D] [Fintype A] [Fintype Z] (p : Directory S C T N)
    (b : Roster C R Unit) (g : Quota C) (m : Marking R N I k cost)
    (M : Mapper p D A Z I price)

local notation "W" => Record (p.data b g m)

def portion (w : W) (c : C) : Finset (Location C D A Z) :=
  univ.filter fun z => p.part b g m w c (M.tile z) (M.piece z)

theorem mem (w : W) (c : C) (z : Location C D A Z) :
    z ∈ M.portion p b g m w c ↔ p.part b g m w c (M.tile z) (M.piece z) := by
  simp [portion]

theorem budget (w : W) (c : C) : (M.portion p b g m w c).card ≤ price := by
  rcases p.unique b g m w c with ⟨n,i,withPair⟩|empty
  · obtain ⟨E,sz,cover⟩ := M.size n i
    refine le_trans (card_le_card ?_) sz
    intro z h
    obtain ⟨ok,eq⟩ := withPair _ _ ((M.mem p b g m w c z).mp h)
    exact cover z ok eq
  · have eq : M.portion p b g m w c = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z h => empty _ _ ((M.mem p b g m w c z).mp h)
    simp [eq]

theorem blocked (w : W) (z : Location C D A Z)
    (unused : ¬∃ c ∈ w.kept, p.holder w.schedule c (M.tile z)) :
    ∃ c, z ∈ M.portion p b g m w c := by
  obtain ⟨c,h⟩ := (p.covered b g m w (M.tile z) (M.piece z)).resolve_left unused
  exact ⟨c,(M.mem p b g m w c z).mpr h⟩

def make (goal : C → ℕ) (tot : ∀ J, g.admissible J → (∑ c ∈ J, goal c) = target)
    (extra : W → Prop) (room : 2*cost ≤ L) :
    Plan C W D A Z b.sender goal target L price where
  fit w := p.light b g m w ∧ extra w
  kept := Record.kept
  active := Record.active
  marks c z := p.mask b m c (M.tile z) (M.piece z)
  portion := M.portion p b g m
  use w _ h := p.intact b g m w h
  total w := tot w.kept (p.totals b g m w)
  assign w c z h := p.assigns b g m w ((M.mem p b g m w c z).mp h)
  small := M.budget p b g m
  cover := by
    intro w c hc d a
    apply M.blocked
    rw [M.core]
    rintro ⟨i,hi,eq⟩
    exact hc ((M.fixed _ i c).mp eq ▸ hi)
  sparse := by
    rintro w ⟨light,_⟩ c hc d
    obtain ⟨E,sz,cover⟩ := light (M.root c) ⟨c,hc,(M.fixed _ c c).mpr rfl⟩
    refine ⟨univ.filter fun a => M.addr a ∈ E,?_,?_⟩
    · refine le_trans ?_ (sz.trans room)
      apply card_le_card_of_injOn M.addr _ M.addr.injective.injOn
      intro a ha
      exact (mem_filter.mp ha).2
    · intro i hi a h
      rw [M.core,M.place] at h
      exact mem_filter.mpr ⟨mem_univ _,cover i hi _ h⟩

end Mapper
end Slots
end
