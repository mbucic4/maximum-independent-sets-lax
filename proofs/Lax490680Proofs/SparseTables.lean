import Lax490680Proofs.Peeling
import Lax490680Proofs.Expansion
import Lax490680Proofs.TrialCount
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Lax490680Proofs

/-!
# Sparse marks for a single pool

The finite counting argument supplies the slot table used in
'MaximumTransversals.Peeling.allocation'. There are D = 1000*R slots per
piece, U ≤ 2^R names, w pieces per name, K requests at the pool, and
K*w^4*D possible indices. We use only exact natural-number inequalities.
-/

open Finset
namespace MaximumTransversals.Peeling

namespace SparseTables

/-- At one size m, the extra factor U+1 pays for the union over sizes.
Even the elementary estimate U^m for the number of m-sets suffices. -/
theorem name_factor {R m U : ℕ} (hr : 0 < R) (hm : 0 < m) (hu : U ≤ 2^R) :
    (U+1) * U.choose m ≤ 2^(m * (250*R)) := by
  have ha : U+1 ≤ 2^(R+1) := by
    rw [pow_succ]
    have : 0 < 2^R := by positivity
    omega
  calc
    _ ≤ 2^(R+1) * (2^R)^m :=
      Nat.mul_le_mul ha ((Nat.choose_le_pow U m).trans (Nat.pow_le_pow_left hu m))
    _ = 2^(R+1+R*m) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h : R ≤ R*m := by simpa using Nat.mul_le_mul_left R hm
      rw [show m * (250 * R) = 250 * (R*m) by ring]
      omega

/-- The deletion cost including the factor 2 per deleted slot available
to pay for all choices of names. -/
theorem deletion_factor {K w D m : ℕ} (hw : 32 ≤ w) (hcap : m ≤ 2*K) :
    2 * (32*w) * (m * (w*D)) ≤ K*w^4*D := by
  have hw2 : 128 ≤ w^2 := by
    exact (by decide : 128 ≤ 32^2).trans (Nat.pow_le_pow_left hw _)
  calc
    _ ≤ 2 * (32*w) * (2*K * (w*D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcap)
    _ = 128 * (K*w^2*D) := by ring
    _ ≤ w^2 * (K*w^2*D) := Nat.mul_le_mul_right _ hw2
    _ = _ := by ring

/-- The count of bad tables at a fixed size, summed over all name sets
of that size, is at most 1/(U+1) of all tables. -/
theorem one_size {U w R K D v j m I L : ℕ}
    (hw : 32 ≤ w) (hr : 0 < R) (hu : U ≤ 2^R)
    (hm : 0 < m) (hcap : m ≤ 2*K) (hD : D = 1000*R)
    (hv : v = m * (w*D)) (hj : j = m * (250*R)) (hfit : j ≤ L)
    (hi : I = K*w^4*D) :
    (U+1) * (U.choose m * (v.choose j * (I^(L-j) * v^j))) ≤ I^L := by
  have names : (U+1) * U.choose m ≤ 2^j := hj.symm ▸ name_factor hr hm hu
  have slots : v.choose j ≤ (32*w)^j :=
    Trials.Count.choose_slots (by rw [hj]; positivity) (by rw [hj, hv, hD]; ring)
  have room : 2 * (32*w) * v ≤ I := by
    rw [hv, hi]
    exact deletion_factor hw hcap
  calc
    _ = ((U+1) * U.choose m) * (v.choose j * (I^(L-j) * v^j)) := by rw [mul_assoc]
    _ ≤ 2^j * ((32*w)^j * (I^(L-j) * v^j)) :=
      Nat.mul_le_mul names (Nat.mul_le_mul_right _ slots)
    _ = (2 * (32*w) * v)^j * I^(L-j) := by
      rw [mul_pow (2 * (32*w)), mul_pow 2]
      ring
    _ ≤ I^j * I^(L-j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left room _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hfit]

/-- Group the tests by the size of the name set. There are at most U
nonempty sizes. This form of the union bound requires no division. -/
theorem sum_lt {N : Type} [Fintype N]
    (tests : Finset (Finset N)) (cost : ℕ → ℕ) {T : ℕ}
    (ht : 0 < T) (pos : ∀ X ∈ tests, 0 < X.card)
    (hc : ∀ X ∈ tests, (Fintype.card N+1) *
      ((Fintype.card N).choose X.card * cost X.card) ≤ T) :
    (∑ X ∈ tests, cost X.card) < T := by
  classical
  let U := Fintype.card N
  let key := fun X : Finset N => X.card-1
  have maps : ∀ X ∈ tests, key X ∈ range U := by
    intro X hx
    have hu : X.card ≤ U := card_le_univ X
    have hp := pos X hx
    exact mem_range.mpr (by unfold key; omega)
  have bound (i : ℕ) :
      (U+1) * (∑ X ∈ tests with key X = i, cost X.card) ≤ T := by
    let B := tests.filter fun X => key X = i
    change (U+1) * (∑ X ∈ B, cost X.card) ≤ T
    rcases B.eq_empty_or_nonempty with hB|hB
    · simp [hB]
    obtain ⟨Y, hy⟩ := hB
    obtain ⟨hy', hyi⟩ := mem_filter.mp hy
    have hs : ∀ X ∈ B, X.card = Y.card := by
      intro X hx
      obtain ⟨hx', hxi⟩ := mem_filter.mp hx
      have hxp := pos X hx'
      have hyp := pos Y hy'
      unfold key at hxi hyi
      omega
    have sub : B ⊆ (univ : Finset N).powersetCard Y.card :=
      fun X hx => mem_powersetCard.mpr ⟨subset_univ X, hs X hx⟩
    have hcard : B.card ≤ U.choose Y.card := by
      simpa only [card_powersetCard, card_univ] using card_le_card sub
    rw [sum_const_nat (m := cost Y.card) (fun X hx => congrArg cost (hs X hx))]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)).trans (hc Y hy')
  have hsum : (U+1) * (∑ X ∈ tests, cost X.card) ≤ U * T := by
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    exact (sum_le_sum (fun i _ => bound i)).trans_eq (by rw [sum_const, Nat.nsmul_eq_mul, card_range])
  by_contra! h
  have hbad := (Nat.mul_le_mul_left (U+1) h).trans hsum
  rw [Nat.succ_mul] at hbad
  omega

end SparseTables

/-- A sparse table for one pool. In the application, every name is split
into w pieces of D slots each. The existence argument itself needs only
the total number of slots per name. -/
theorem exists_sparse {S N : Type} [Fintype S] [Fintype N] [DecidableEq S] [DecidableEq N]
    {w R K D : ℕ} (g : S → N) (A : Finset S)
    (hw : 32 ≤ w) (hr : 0 < R) (hu : Fintype.card N ≤ 2^R) (hk : 0 < K)
    (hD : D = 1000*R) (size : ∀ x : N, (fiber g A x).card = w * D) :
    ∃ f : S → Fin (K*w^4*D), Sparse g f A K (250*R) := by
  let tests : Finset (Finset N) := univ.filter fun X => 0 < X.card ∧ X.card ≤ 2*K
  let slots := fun X : Finset N => owned g A X
  let j := fun X : Finset N => X.card * (250*R)
  let I := K*w^4*D
  let L := Fintype.card S
  let v := fun m => m * (w*D)
  let t := fun m => m * (250*R)
  let cost := fun m => (v m).choose (t m) * (I^(L-t m) * (v m)^(t m))
  have hs : ∀ X : Finset N, (slots X).card = v X.card := by
    intro X
    exact (sum_fibers g A X).symm.trans (sum_const_nat (fun x _ => size x))
  have hd : 0 < D := by omega
  have hi : 0 < I := by unfold I; positivity
  have hfit : ∀ X : Finset N, t X.card ≤ L := by
    intro X
    have h : 250*R ≤ w*D := by
      have hw' : 1 ≤ w := by omega
      have h' := Nat.mul_le_mul_right D hw'
      omega
    exact (Nat.mul_le_mul_left X.card h).trans ((hs X).symm.le.trans (card_le_univ _))
  have hc : (∑ X ∈ tests, cost X.card) < I^L := by
    refine SparseTables.sum_lt tests cost (by positivity)
      (fun X hx => (mem_filter.mp hx).2.1) ?_
    intro X hx
    obtain ⟨hp, ht⟩ := (mem_filter.mp hx).2
    exact SparseTables.one_size hw hr hu hp ht hD rfl rfl (hfit X) rfl
  have count : (∑ X ∈ tests, (slots X).card.choose (j X) *
      (Fintype.card (Fin I) ^ (L - j X) * (slots X).card ^ (j X))) <
      Fintype.card (Fin I) ^ L := by
    simp only [Fintype.card_fin, hs]
    exact hc
  obtain ⟨f, hf⟩ := Expansion.exists_expanding (R := Fin I) tests slots j count
  refine ⟨f, ?_⟩
  intro X hx
  by_cases hp : 0 < X.card
  · exact hf X (mem_filter.mpr ⟨mem_univ _, hp, hx⟩)
  · have hz : X.card = 0 := by omega
    have hzero : (owned g A X).card = 0 := by
      simpa only [v, hz, zero_mul] using hs X
    rw [hzero]
    exact Nat.zero_le _

end MaximumTransversals.Peeling
