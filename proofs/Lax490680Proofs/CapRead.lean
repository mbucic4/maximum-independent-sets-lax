import Lax490680Proofs.CapGraph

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

def seen (J : Finset (Output V D A Z)) (c : {c // V c}) (d : D) : Finset (A × Label) :=
  univ.filter fun p => Sum.inl (c,d,p.1,p.2) ∈ J

omit [Fintype D] in
@[simp] theorem mem_seen {c : {c // V c}} {d : D} {p : A × Label} :
    p ∈ seen J c d ↔ Sum.inl (c,d,p.1,p.2) ∈ J := by simp [seen]

def readLabel (col : A → Y) (J : Finset (Output V D A Z))
    (c : {c // V c}) (d : D) (l : Label) : Prop :=
  ∀ y, ∃ a : A, Sum.inl (c,d,a,l) ∈ J ∧ col a ≠ y

theorem mono (safe : Safe (F.build q) J) (c : {c // V c}) (d : D)
    {a b : A} {l m : Label}
    (ha : Sum.inl (c,d,a,l) ∈ J) (hb : Sum.inl (c,d,b,m) ∈ J)
    (diff : col a ≠ col b) : l = m :=
  Classical.byContradiction fun neq => safe _ ha _ hb ⟨diff,.inl (.inl ⟨rfl,rfl,.inr neq⟩)⟩

theorem split (safe : Safe (F.build q) J) (c : {c // V c}) (d : D) :
    (∃ l, readLabel col J c d l) ∨ 100*(seen J c d).card ≤ 4*Fintype.card A ∨
      ¬Balanced col := by
  by_cases bal : Balanced col
  · by_cases emp : (seen J c d).Nonempty
    · obtain ⟨⟨a,l⟩,ha⟩ := emp
      have ha' : Sum.inl (c,d,a,l) ∈ J := mem_seen.mp ha
      by_cases ds : ∃ p ∈ seen J c d, col a ≠ col p.1
      · obtain ⟨⟨b,m⟩,hb,hc⟩ := ds
        have hb' : Sum.inl (c,d,b,m) ∈ J := mem_seen.mp hb
        have e : l = m := mono safe c d ha' hb' hc
        subst m
        left
        refine ⟨l,fun y => ?_⟩
        by_cases ey : col a = y
        · exact ⟨b,hb',ey ▸ Ne.symm hc⟩
        · exact ⟨a,ha',ey⟩
      right; left
      have sub : seen J c d ⊆ (univ.filter fun b => col b = col a) ×ˢ (univ : Finset Label) :=
        fun p hp => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          Eq.symm (Classical.byContradiction fun h => ds ⟨p,hp,h⟩)⟩,mem_univ _⟩
      have h := card_le_card sub
      rw [card_product,card_univ,show Fintype.card Label = 4 from by decide] at h
      have := bal (col a)
      omega
    · right; left; rw [not_nonempty_iff_eq_empty.mp emp]; simp
  exact .inr (.inr bal)

theorem unique_label (safe : Safe (F.build q) J) (c : {c // V c}) (d : D)
    {l : Label} (read : readLabel col J c d l) {p : A × Label}
    (hp : p ∈ seen J c d) : p.2 = l := by
  obtain ⟨b,hb,diff⟩ := read (col p.1)
  exact mono safe c d (mem_seen.mp hp) hb (Ne.symm diff)

theorem seen_le (safe : Safe (F.build q) J) (bal : Balanced col)
    (c : {c // V c}) (d : D) : (seen J c d).card ≤ F.value c.val d := by
  rcases split safe c d with ⟨l,h⟩|hs|hn
  · have u (p) (hp : p ∈ seen J c d) : Sum.inl (c,d,p.1,l) ∈ J := by
      rw [← unique_label safe c d h hp]
      exact mem_seen.mp hp
    have inj : Set.InjOn Prod.fst (↑(seen J c d) : Set (A × Label)) :=
      fun _ hp _ hz e => Prod.ext e
        ((unique_label safe c d h hp).trans (unique_label safe c d h hz).symm)
    have ok : Safe (F.body c.val d) ((seen J c d).image Prod.fst) := by
      intro a ha b hb edge
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact safe _ (u _ hp) _ (u _ hz)
        ⟨F.color _ _ _ _ edge,.inl (.inl ⟨rfl,rfl,.inl ⟨edge,rfl⟩⟩)⟩
    exact (card_image_of_injOn inj).symm.le.trans (ok.ind.card_le_indepNum.trans (F.size _ _))
  · have := F.large c.val d
    omega
  · exact False.elim (hn bal)

def decode (col : A → Y) (q : C → D → Clause B) (J : Finset (Output V D A Z)) (b : B) : Bool :=
  decide (∃ c : {c // V c}, ∃ d j, readLabel col J c d (some j) ∧ q c.val d j = (b,true))

theorem reads [Nonempty A] (safe : Safe (F.build q) J) (c : {c // V c}) (d : D) (j : Fin 3)
    (read : readLabel col J c d (some j)) : Holds (decode col q J) (q c.val d) := by
  refine ⟨j,?_⟩
  generalize he : q c.val d j = pair
  rcases pair with ⟨b,_|_⟩
  · apply decide_eq_false
    rintro ⟨i,e,k,hu,eq⟩
    obtain ⟨a,ha,_⟩ := read (col (Classical.arbitrary A))
    obtain ⟨a',ha',ne⟩ := hu (col a)
    exact safe _ ha' _ ha ⟨ne,.inl (.inr (.inl ⟨b,⟨i,e,a',k,rfl,eq⟩,⟨c,d,a,j,rfl,he⟩⟩))⟩
  · exact decide_eq_true ⟨c,d,j,read,he⟩
end Board

end
end Slots
