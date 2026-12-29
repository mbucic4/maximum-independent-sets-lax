/-
Matching requested pieces to the general rows. Only the existence
of one good record per set of omissions needs this matching.
-/
import Lax490680Proofs.Rows

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Nested

open MaximumTransversals.Peeling
variable {R N P : Type}

structure Marking (R N P : Type) (k cost : ℕ) where
  mark : R → N → Finset P
  assign : ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
    ∃ job : R → Option (N × P),
      (∀ r z, job r = some z → z.2 ∈ mark r z.1 ∧ r ∉ L) ∧
      (∀ n ∈ X, ∀ p : P, ∃ r, job r = some (n,p)) ∧
      (∀ n ∉ X, ∃ E : Finset P, E.card ≤ cost ∧ ∀ r z, job r = some z → mark r n ⊆ E)

theorem have_marking (R N P : Type) [Fintype R] [Fintype N] [Fintype P]
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (cap : k < 2 ^ m)
    (names : Fintype.card N ≤ 2 ^ m) (wide : 32 ≤ Fintype.card P)
    (room : 2*m*k*(Fintype.card P)^4*(1000*m) ≤ Fintype.card R) :
    Nonempty (Marking R N P k (m*(500*m))) := by
  obtain ⟨M,ok⟩ := Lax490680.Allocation.allocate R N P m k hm hk cap names wide room
  refine ⟨M,?_⟩
  intro L l X x
  obtain ⟨U,hu,⟨owner,ho,one⟩,few⟩ := ok L l X x
  let addr : (↥X × P) → R := fun z => owner z.1.val z.2
  have inj : Function.Injective addr := by
    rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ h
    obtain ⟨rfl,rfl⟩ := one a ha i b hb j h
    rfl
  let job (r : R) := (Function.partialInv addr r).map (fun p => (p.1.val,p.2))
  have sure {r : R} {z : N × P} (h : job r = some z) : r ∈ U ∧ z.2 ∈ M r z.1 := by
    unfold job at h
    obtain ⟨⟨n,p⟩,he,rfl⟩ := Option.map_eq_some_iff.mp h
    have := (inj.isPartialInv _ _).mp he
    subst r
    exact ho n.val n.property p
  refine ⟨job,fun _ _ h => ⟨(sure h).2,(mem_sdiff.mp (hu (sure h).1)).2⟩,?_,?_⟩
  · intro n hn p
    have eq := Function.partialInv_left inj (⟨n,hn⟩,p)
    exact ⟨addr (⟨n,hn⟩,p),by unfold job; rw [eq]; rfl⟩
  · intro n hn
    exact ⟨_,few _ hn,fun r _ hr _ ha => mem_biUnion.mpr ⟨r,(sure hr).1,ha⟩⟩

end Nested
end
