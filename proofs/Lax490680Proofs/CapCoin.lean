import Lax490680Proofs.CapRead

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

variable {C W D A Z Y B : Type} {V : C → Prop} {s : C → ℕ}
    {t L price gap lim x r : ℕ} {col : A → Y} {ty : Z → Y}

variable [Fintype D] [Fintype A] {P : Plan C W D A Z V s t L price}

namespace Board
variable {F : Board P col ty r x} {q : C → D → Clause B}
    {J : Finset (Output V D A Z)}

def seenAt (J : Finset (Output V D A Z)) (c : {c // V c}) (d : D) (a : A) :=
  univ.filter fun l : Label => Sum.inl (c,d,a,l) ∈ J

def coin (J : Finset (Output V D A Z)) (u : Latent V D → A → ℕ)
    (c : C) (d : D) (a : A) :=
  if h : V c then (seenAt J ⟨c,h⟩ d a).card else u (⟨c,h⟩,d) a

def cash (J : Finset (Output V D A Z)) (u : Latent V D → A → ℕ) :
    Location C D A Z → ℕ
  | .inl (c,d,a) => coin J u c d a
  | .inr z => if Sum.inr z ∈ J then 1 else 0

def trace [Fintype Z] (J : Finset (Output V D A Z)) :=
  univ.filter fun z => Sum.inr z ∈ J

variable {u : Latent V D → A → ℕ}

theorem tally {I H : Type} [Fintype I] [DecidableEq H] (f : I → H) (J : Finset H) :
    (∑ i, if f i ∈ J then 1 else 0 : ℕ) = (univ.filter fun i => f i ∈ J).card := by
  refine Eq.trans ?_ (sum_boole (R := ℕ) (fun i => f i ∈ J) univ)
  apply sum_congr rfl
  intro i _
  by_cases h : f i ∈ J <;> simp [h]

omit [Fintype D] in
theorem seen_sum (J : Finset (Output V D A Z)) (c : {c // V c}) (d : D) :
    ∑ a, (seenAt J c d a).card = (seen J c d).card := by
  have hh : ∑ p : A × Label, (if Sum.inl (c,d,p.1,p.2) ∈ J then 1 else 0 : ℕ) =
      (seen J c d).card := by
    refine (tally (fun p : A × Label => Sum.inl (c,d,p.1,p.2)) J).trans ?_
    apply congrArg Finset.card
    ext p; simp
  rw [← hh,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  refine (tally (fun l : Label => Sum.inl (c,d,a,l)) J).trans ?_ |>.symm
  apply congrArg Finset.card
  ext l; simp [seenAt]

omit [Fintype D] in
theorem coin_sum (J : Finset (Output V D A Z)) (u : Latent V D → A → ℕ)
    (c : {c // V c}) (d : D) :
    ∑ a, coin J u c.val d a = (seen J c d).card := by
  simp only [coin,dif_pos c.property]
  exact seen_sum J c d

structure Valid (F : Board P col ty r x) (q : C → D → Clause B)
    (J : Finset (Output V D A Z)) (u : Latent V D → A → ℕ) : Prop where
  safe : Safe (F.build q) J
  bal : Balanced col
  one : ∀ p a, u p a ≤ 4
  score : ∀ p, ∑ a, u p a ≤ r
  clean : ∀ z ∈ J, ∀ p a, F.contact z p a → u p a = 0

namespace Valid
variable (h : Valid F q J u)
include h

theorem coin_le (c : C) (d : D) (a : A) : coin J u c d a ≤ 4 := by
  unfold coin
  split
  · exact card_le_univ _
  · exact h.one _ _

theorem le (c : C) (d : D) : ∑ a, coin J u c d a ≤ F.value c d := by
  by_cases hv : V c
  · rw [coin_sum J u ⟨c,hv⟩ d]
    exact seen_le h.safe h.bal _ _
  · simp only [coin,dif_neg hv,F.plain _ hv]
    exact h.score _

theorem cash_le (z : Location C D A Z) : cash J u z ≤ 4 := by
  rcases z with ⟨c,d,a⟩|z
  · exact h.coin_le c d a
  · change (if Sum.inr z ∈ J then 1 else 0 : ℕ) ≤ 4
    split <;> decide

theorem unmarked (c : {c // V c}) (d : D)
    (star : readLabel col J c d none)
    (z : Location C D A Z) (mark : P.marks c.val z) : cash J u z = 0 := by
  rcases z with ⟨e,f,b⟩|y
  · obtain ⟨a,ha,ne⟩ := star (col b)
    have send : sends (Sum.inl (c,d,a,none) : Output V D A Z) c.val :=
      ⟨c,d,a,rfl,rfl⟩
    change coin J u e f b = 0
    unfold coin
    split
    next t =>
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro l hl
      exact h.safe _ ha _ (mem_filter.mp hl).2 ⟨ne,.inl (.inr (.inr ⟨_,send,mark⟩))⟩
    next t =>
      exact h.clean _ ha _ _ ⟨ne,.inr ⟨_,send,mark⟩⟩
  · obtain ⟨a,ha,ne⟩ := star (ty y)
    apply if_neg
    intro hy
    exact h.safe _ ha _ hy ⟨ne,.inl (.inr (.inr ⟨c.val,⟨c,d,a,rfl,rfl⟩,mark⟩))⟩

theorem unit_le [Fintype Z] (w : W) (c : C) :
    (trace J ∩ F.part w c).card + ∑ d, ∑ a, coin J u c d a ≤ s c := by
  have ok : Safe F.graph (trace J) := fun _ hz _ hw e =>
    h.safe _ (mem_filter.mp hz).2 _ (mem_filter.mp hw).2
      ⟨F.proper _ _ e,.inl (.inl e)⟩
  refine F.upper w c _ ok _ (h.coin_le c) (h.le c) ?_
  intro z hz d a e
  have ne := F.colored _ _ _ _ e
  have mem : Sum.inr z ∈ J := (mem_filter.mp hz).2
  unfold coin
  split
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro l hl
    exact h.safe _ mem _ (mem_filter.mp hl).2 ⟨ne,.inl (.inl e)⟩
  · exact h.clean _ mem _ _ ⟨ne,.inl ⟨_,rfl,e⟩⟩

end Valid

theorem total_cash [Fintype C] [Fintype Z] (J : Finset (Output V D A Z))
    (u : Latent V D → A → ℕ) :
    J.card + ∑ p, ∑ a, u p a = ∑ z, cash J u z := by
  have eq : J.card = ∑ z, (if z ∈ J then 1 else 0 : ℕ) := by simp
  rw [eq,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,cash]
  rw [← Fintype.sum_subtype_add_sum_subtype V (fun c => ∑ d, ∑ a, coin J u c d a)]
  have yes (c : {c // V c}) (d : D) (a : A) :
      coin J u c.val d a = ∑ l : Label, (if Sum.inl (c,d,a,l) ∈ J then 1 else 0 : ℕ) := by
    rw [coin,dif_pos c.property]
    refine (tally (fun l : Label => Sum.inl (c,d,a,l)) J).trans ?_ |>.symm
    apply congrArg Finset.card
    ext l; simp [seenAt]
  have no (c : {c // ¬V c}) (d : D) (a : A) :
      coin J u c.val d a = u (c,d) a := by rw [coin,dif_neg c.property]
  simp only [yes,no]
  omega
end Board

end
end Slots
