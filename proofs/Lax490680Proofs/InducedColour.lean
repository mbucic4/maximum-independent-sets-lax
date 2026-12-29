import Lax490680Proofs.InducedSlots

namespace Lax490680Proofs

/-!
## Simultaneous matchings for coloured positions

Excluding exceptional sources prevents permanent-to-exterior contacts.
For exterior-to-exterior contacts one must also rule out an edge with
both ends in the list of the same excluded source. Give each colour
one plan, chosen so that no source is exceptional in two plans for
the same receiver. This is sufficient for any properly coloured exterior,
including exterior graphs with many edges.
-/

open Finset MaximumTransversals.Bins
open scoped Classical
noncomputable section
namespace Nested.Induced

variable {S Y X Z : Type} {r : ℕ}

structure Family (S X Y : Type) (r : ℕ) where
  plan : Y → Plan S X r
  exclusive : ∀ s x i j, ¬(plan i).live s x → ¬(plan j).live s x → i = j

namespace Family
variable (F : Family S X Y r)

def live (s : S) (x : X) : Prop := ∀ i, (F.plan i).live s x

def put (s : S) (c : X × Z) (i : Y) : Exterior X Z r :=
  ((F.plan i).repeatAt Z).addr s c

theorem inj (s : S) (i : Y) :
    Function.Injective (fun c : X × Z => F.put s c i) :=
  ((F.plan i).repeatAt Z).inj s

theorem permanent (s t : S) (ne : s ≠ t) (c : X × Z)
    (ok : F.live s c.1) (i : Y) (d : X × Z) :
    F.put t c i ≠ F.put s d i :=
  (F.plan i).clear s t c (ok i) ne d

/-- Two reuses from the same origin have the same colour, even when
the installing schedules are different. -/
theorem exterior (s t u : S) (nt : s ≠ t) (nu : s ≠ u) (c : X × Z)
    (i j : Y) (d e : X × Z)
    (a : F.put t c i = F.put s d i) (b : F.put u c j = F.put s e j) : i = j :=
  F.exclusive s c.1 i j
    (fun h => (F.plan i).clear _ _ _ h nt d a) (fun h => (F.plan j).clear _ _ _ h nu e b)

variable [Fintype X] [Fintype Y]

theorem losses (s : S) :
    (univ.filter fun x => ¬F.live s x).card * 2^r ≤ Fintype.card Y * Fintype.card X := by
  let B := fun i => univ.filter fun x => ¬(F.plan i).live s x
  have sub : (univ.filter fun x => ¬F.live s x) ⊆ univ.biUnion B := by
    intro x h
    obtain ⟨i,hi⟩ := not_forall.mp (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _ : Y, Fintype.card X := le_of_eq <| sum_congr rfl fun i _ => (F.plan i).losses s
    _ = _ := by simp

def repeatAt (Z : Type) : Family S (X × Z) Y r where
  plan i := (F.plan i).repeatAt Z
  exclusive s x := F.exclusive s x.1

def request (s : S) (D : Finset (X × Z)) : Finset (Y × Name X Z r) :=
  univ.biUnion fun i => ((F.plan i).request s D).image (Prod.mk i)

end Family

namespace Centred

def centre (b : Fin r → Bool) : Word r := fun j => if b j then 2 else 0

lemma disjoint (w : Word r) (a b : Fin r → Bool)
    (ha : Bad (w - centre a)) (hb : Bad (w - centre b)) : a = b := by
  funext j
  have x := ha j
  have y := hb j
  have rule : ∀ (z : ZMod 4) (u v : Bool),
      (z-(if u then 2 else 0) = 0 ∨ z-(if u then 2 else 0) = 1) →
      (z-(if v then 2 else 0) = 0 ∨ z-(if v then 2 else 0) = 1) → u = v := by
    decide
  exact rule (w j) (a j) (b j) x y

variable {Γ : Type} [DecidableEq Γ] {l : ℕ} [NeZero l]

def one (a : Word r) (T : S → Finset Γ) (length : ∀ s, (T s).card = l)
    (few : ∀ s t, s ≠ t → (T s ∩ T t).card * 4 < l) :
    Plan S (Fin r → Point Γ 4 l) r where
  bin s x i := bin (T s) (x i) - a i
  move s x i := ((forceEquiv (T s) (length s) (a i)) (x i)).2.val
  zero := by
    intro s x
    funext i
    exact sub_eq_zero.mpr ((forceEquiv (T s) (length s) (a i)) (x i)).2.property
  inj := by
    intro s x y h
    obtain ⟨eq,b⟩ := Prod.mk.inj h
    funext i
    apply (forceEquiv (T s) (length s) (a i)).injective
    exact Prod.ext (sub_left_inj.mp (congrFun b i)) (Subtype.ext (congrFun eq i))
  onto := by
    intro s y w h
    let e := fun i => forceEquiv (T s) (length s) (a i)
    let z := fun i => (w i + a i,
      (⟨y i,sub_eq_zero.mp (congrFun h i)⟩ : {x : Point Γ 4 l // bin (T s) x = a i}))
    refine ⟨fun i => (e i).symm (z i), ?_, ?_⟩
    · funext i
      exact congrArg (fun p => p.2.val) ((e i).apply_symm_apply (z i))
    · funext i
      exact sub_eq_iff_eq_add.mpr (congrArg Prod.fst ((e i).apply_symm_apply (z i)))
  meet := by
    intro s t ne x h i
    have e := force_exposure (T t) (T s) (length t) (few _ _ ne) (x i) (a i) (a i)
      (sub_eq_zero.mp (congrFun h i))
    rcases e with eq|eq
    · exact .inl (sub_eq_zero.mpr eq)
    · exact .inr (sub_eq_iff_eq_add.mpr (eq.trans (add_comm _ _)))

def many (code : Y ↪ (Fin r → Bool)) (T : S → Finset Γ)
    (length : ∀ s, (T s).card = l)
    (few : ∀ s t, s ≠ t → (T s ∩ T t).card * 4 < l) :
    Family S (Fin r → Point Γ 4 l) Y r where
  plan i := one (centre (code i)) T length few
  exclusive := by
    intro s x i j a b
    exact code.injective (disjoint (fun k => bin (T s) (x k)) (code i) (code j)
      (not_not.mp a) (not_not.mp b))

end Centred
end Nested.Induced
end
