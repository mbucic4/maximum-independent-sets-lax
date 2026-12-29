import Lax490680Proofs.CapPaint
import Lax490680Proofs.CapMachine
import Lax490680Proofs.SamplePresent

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

variable [Fintype C] [Fintype Z] {N : ℕ}

omit [Fintype Z] in
theorem Machine.palette (T : Machine F B) (w : W) : Nonempty (Paint P T.clauses w) := by
  obtain ⟨m,hm⟩ := T.honest w
  have lab (c : C) (d : D) : ∃ l : Label, (l = none → P.active w c) ∧
      ∀ j, l = some j → m (T.clauses c d j).1 = (T.clauses c d j).2 := by
    by_cases h : P.active w c
    · exact ⟨none,fun _ => h,fun _ eq => nomatch eq⟩
    obtain ⟨j,hj⟩ := hm c h d
    exact ⟨some j,by simp,by intro j' e; obtain rfl := Option.some.inj e; exact hj⟩
  choose l star read using lab
  exact ⟨⟨l,m,star,read⟩⟩

omit [Fintype Z] in
theorem Machine.lift (T : Machine F B) (w : W) (I : Finset Z) (S : C → Finset D)
    (E : Finset (Up V D A Z)) (T₀ : Input F N w I S)
    (hI : ∀ z ∈ I, Sum.inr (Sum.inr z) ∉ E)
    (hD : ∀ i : {c // ¬V c}, ∀ d ∈ S i.val, Sum.inl (i,d) ∉ E)
    (hA : ∀ i : {c // V c}, ∀ d ∈ S i.val, ∀ l (M : Finset A), M.card ≤ N →
       ∃ J : Finset A, Safe (F.body i.val d) J ∧ J.card = F.value i.val d ∧
         ∀ a ∈ J, a ∉ labelLoss V E i d l ∧ a ∉ M) :
    ∃ J, (T.frame N).Ready E J (Gather.pack (fun i : {c // ¬V c} => S i.val)) ∧
      ∀ i d a l, Sum.inl (i,d,a,l) ∈ J → d ∈ S i.val := by
  obtain ⟨R⟩ := T.palette w
  have aux (i : {c // V c}) (d : D) : ∃ J : Finset A, Safe (F.body i.val d) J ∧
      J.card = (if d ∈ S i.val then F.value i.val d else 0) ∧
      ∀ a ∈ J, d ∈ S i.val ∧ a ∉ labelLoss V E i d (R.l i.val d) ∧
        (∀ z ∈ I, ¬F.touch z i.val d a) ∧ (∀ c, P.active w c → ¬P.marks c (.inl (i.val,d,a))) := by
    by_cases h : d ∈ S i.val
    · obtain ⟨M,small,tch,msk⟩ := T₀.width _ d h
      obtain ⟨J,ok,size,avoid⟩ := hA i d h (R.l i.val d) M small
      rw [if_pos h]
      exact ⟨J,ok,size,fun a ha => ⟨h,(avoid _ ha).1,
        fun z hz e => (avoid _ ha).2 (tch z hz _ e),
        fun c hc e => (avoid _ ha).2 (msk c hc _ e)⟩⟩
    · exact ⟨∅,by simp [Safe,h]⟩
  choose H ok size clean using aux
  have J : Fill F w I S H := ⟨size,ok,fun i d a ha => (clean i d a ha).2.2.1,
    fun i d a ha => (clean i d a ha).2.2.2⟩
  refine ⟨painted R I H,⟨T₀.safePaint R J,T₀.sizePaint R J,?_,?_,?_⟩,?_⟩
  · rintro (⟨i,d,a,l⟩|z) hz
    · obtain ⟨ha,rfl⟩ := painted_left.mp hz
      exact fun he => (clean i d a ha).2.1 (mem_labelLoss.mpr he)
    · exact hI z (painted_right.mp hz)
  · rintro ⟨i,d⟩ hd
    exact hD i d (by rw [Gather.pack_mem] at hd; exact hd)
  · rintro ⟨i,d⟩ hd
    exact T₀.widthPaint R i d (by rw [Gather.pack_mem] at hd; exact hd)
  · exact fun i d a _ h => (clean i d a (painted_left.mp h).1).1

end Board

end
end Slots
