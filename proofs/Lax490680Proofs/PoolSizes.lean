/-
Simple replication with disjoint pools. At step j, take two to the
power j+1 copies of each index. This costs at most 2*k*W rows per
step, also when the number of requests is odd.
-/
import Lax490680Proofs.SparseTables
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

import Lax490680.Allocation

namespace Lax490680Proofs

namespace MaximumTransversals.Peeling
open Finset
variable {R S N P : Type}

theorem split_pools [Fintype R] [DecidableEq R] {m v : ℕ}
    (room : m * v ≤ Fintype.card R) :
    ∃ pool : ℕ → Finset R, (∀ j < m, (pool j).card = v) ∧
      ∀ j < m, ∀ i < j, ∀ r ∈ pool j, r ∉ pool i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin m × Fin v) (β := R) (by simpa using room)
  let take := fun (j : Fin m) (t : Fin v) => e (j,t)
  let pool (j : ℕ) := if h : j < m then univ.image (take ⟨j,h⟩) else ∅
  refine ⟨pool, ?_, ?_⟩
  · intro j hj
    have inj : Function.Injective (take ⟨j,hj⟩) := by
      intro a b eq
      exact congrArg Prod.snd (e.injective eq)
    simp only [pool, hj, ↓reduceDIte, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · intro j hj i hi r h h'
    have lt := hi.trans hj
    simp only [pool, hj, lt, ↓reduceDIte] at h h'
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,eq⟩ := mem_image.mp h'
    exact hi.ne (congrArg (fun z => z.1.val) (e.injective eq))

theorem distribute_pool [DecidableEq R] (Q : Finset R) (v c : ℕ)
    (room : v*c ≤ Q.card) :
    ∃ ρ : R → ℕ, ∀ i < v, c ≤ (fiber ρ Q i).card := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin v × Fin c) (β := Q) (by simpa using room)
  let ρ (r : R) : ℕ := if h : ∃ t, (e t).val = r then h.choose.1.val else 0
  refine ⟨ρ,?_⟩
  intro i hi
  let a : Fin v := ⟨i,hi⟩
  let get := fun (j : Fin c) => (e (a,j)).val
  have inj : Function.Injective get := by
    intro x y he
    exact congrArg Prod.snd (e.injective (Subtype.ext he))
  have sub : univ.image get ⊆ fiber ρ Q i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_fiber.mpr ⟨(e (a,j)).property,?_⟩
    have has : ∃ t, (e t).val = get j := ⟨(a,j),rfl⟩
    have same := e.injective (show e has.choose = e (a,j) from Subtype.ext has.choose_spec)
    simp only [ρ, has, ↓reduceDIte, same]
    rfl
  simpa [card_image_of_injective _ inj] using card_le_card sub

theorem replication {k j W d : ℕ} (h : 0 < k/2^j) (pos : 0 < d) :
    (k / 2^j * W) * 2^(j+1) ≤ 2*k*W ∧ k ≤ k / 2^j * d * 2^(j+1) := by
  have q : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have eu := Nat.div_add_mod k (2^j)
  have rem := Nat.mod_lt k q
  have low := Nat.mul_le_mul_left (2^j) (show 1 ≤ k/2^j from h)
  rw [Nat.mul_one] at low
  constructor
  · calc
      _ = 2*(2^j * (k/2^j))*W := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  · calc
      k ≤ 2*(2^j * (k/2^j)) := by omega
      _ = k / 2^j * 1 * 2^(j+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pos)

/-- Once a table is available for each positive capacity, the stated
row budget suffices for a single mark system against all losses. -/
theorem of_tables [Fintype R] [DecidableEq R] [Nonempty R]
    [DecidableEq S] [DecidableEq N] [DecidableEq P]
    {m k W d : ℕ} (g : S → N) (p : S → P) (A : Finset S)
    (hd : 0 < d) (cap : k < 2 ^ m) (room : m * (2*k*W) ≤ Fintype.card R)
    (many : ∀ x : N, ∀ b : P, 4*d ≤ (piece g p A x b).card)
    (tables : ∀ K : ℕ, 0 < K → ∃ f : S → Fin (K*W), Sparse g f A K d) :
    ∃ M : R → N → Finset P, ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
      ∃ U ⊆ univ \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (2*d) := by
  obtain ⟨pool,size,dis⟩ := split_pools room
  have build (j : ℕ) : ∃ (f : S → ℕ) (ρ : R → ℕ),
      j < m → 0 < k / 2^j →
        Sparse g f A (k / 2^j) d ∧ 0 < 2^(j+1) ∧
        (∀ i ∈ A.image f, 2^(j+1) ≤ (fiber ρ (pool j) i).card) ∧
        k ≤ (k/2^j)*d*2^(j+1) := by
    by_cases ok : j < m ∧ 0 < k / 2^j
    · obtain ⟨hj,hk⟩ := ok
      obtain ⟨s,t⟩ := tables _ hk
      obtain ⟨l,r⟩ := replication (W := W) hk hd
      obtain ⟨ρ,hρ⟩ := distribute_pool (pool j) _ _ (l.trans_eq (size j hj).symm)
      refine ⟨Fin.val ∘ s,ρ,fun _ _ => ⟨?_,Nat.pow_pos (by decide),?_,r⟩⟩
      · intro Y hY
        rw [← image_image,card_image_of_injective _ Fin.val_injective]
        exact t Y hY
      · intro i hi
        obtain ⟨x,_,rfl⟩ := mem_image.mp hi
        exact hρ _ (s x).isLt
    · exact ⟨fun _ => 0,fun _ => 0,fun hj hk => (ok ⟨hj,hk⟩).elim⟩
  choose f ρ hf using build
  exact allocation g p A f ρ (fun j => 2^(j+1)) hd cap
    (fun j _ => subset_univ (pool j)) dis many hf

/--
---
conclusion: Lax490680.Allocation.allocate
---
Use a sparse incidence table in each of a sequence of pools.
Peel off columns with many collisions, cover a fixed fraction of the
others and pass the remainder to the next pool. Replication absorbs
the deleted rows.
-/
theorem sparse_allocation (R N P : Type) [Fintype R] [Fintype N] [Fintype P]
    [DecidableEq R] [DecidableEq N] [DecidableEq P]
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (cap : k < 2 ^ m)
    (names : Fintype.card N ≤ 2 ^ m) (wide : 32 ≤ Fintype.card P)
    (room : 2*m*k*(Fintype.card P)^4*(1000*m) ≤ Fintype.card R) :
    ∃ M : R → N → Finset P, ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
      ∃ U ⊆ univ \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (500*m) := by
  let D := 1000*m
  let w := Fintype.card P
  let W := w^4*D
  let S := N × P × Fin D
  let g (t : S) := t.1
  let p (t : S) := t.2.1
  have pos : 0 < Fintype.card P := by omega
  let _ : Nonempty R := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) room)
  have size (x : N) : (fiber g univ x).card = w * D := by
    let row := fun a : P × Fin D => (x,a)
    have inj : Function.Injective row := fun _ _ e => congrArg Prod.snd e
    have eq : fiber g univ x = univ.image row := by
      ext ⟨a,b,c⟩
      constructor
      · intro h
        have eq : a = x := (mem_fiber.mp h).2
        exact mem_image.mpr ⟨(b,c),mem_univ _,by rw [eq]⟩
      · intro h
        obtain ⟨t,_,eq⟩ := mem_image.mp h
        exact mem_fiber.mpr ⟨mem_univ _,(congrArg Prod.fst eq).symm⟩
    rw [eq,card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_fin]
  have many (x : N) (b : P) : 4*(250*m) ≤ (piece g p univ x b).card := by
    let slot := fun t : Fin D => (x,b,t)
    have inj : Function.Injective slot := fun _ _ e => congrArg (fun z => z.2.2) e
    have sub : univ.image slot ⊆ piece g p univ x b := by
      intro a ha
      obtain ⟨t,_,rfl⟩ := mem_image.mp ha
      exact mem_fiber.mpr ⟨mem_fiber.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at h
    unfold D at h
    omega
  have rs : m * (2*k*W) ≤ Fintype.card R := by
    unfold W w D
    exact le_trans (le_of_eq (by ring)) room
  have tables (K : ℕ) (hK : 0 < K) : ∃ f : S → Fin (K*W), Sparse g f univ K (250*m) := by
    have eq : K * W = K*w^4*D := (Nat.mul_assoc _ _ _).symm
    rw [eq]
    exact exists_sparse g univ wide hm names hK rfl size
  have result := of_tables g p univ (by omega : 0 < 250*m) cap rs many tables
  rwa [show 2*(250*m) = 500*m by omega] at result

end MaximumTransversals.Peeling
