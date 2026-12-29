import Lax490680Proofs.CapCoin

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

variable [Fintype C] [Fintype Z] {u : Latent V D → A → ℕ}

def bundle (F : Board P col ty r x) (w : W) (c : C) : Finset (Location C D A Z) :=
  univ.filter fun z => match z with
    | .inl y => y.1 = c
    | .inr z => z ∈ F.part w c

theorem bundle_sum (F : Board P col ty r x) (J : Finset (Output V D A Z))
    (u : Latent V D → A → ℕ) (w : W) (c : C) :
    ∑ z ∈ F.bundle w c, cash J u z =
      (trace J ∩ F.part w c).card + ∑ d, ∑ a, coin J u c d a := by
  unfold bundle
  rw [sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,add_comm]
  congr 1
  · have eq : trace J ∩ F.part w c =
        univ.filter fun z => z ∈ F.part w c ∧ Sum.inr z ∈ J := by
      ext z; simp [trace,and_comm]
    rw [eq]
    refine Eq.trans ?_ (sum_boole (R := ℕ)
      (fun z => z ∈ F.part w c ∧ Sum.inr z ∈ J) univ)
    apply sum_congr rfl
    intro z _
    by_cases v : z ∈ F.part w c <;> by_cases i : Sum.inr z ∈ J <;> simp [v,i,cash]
  · simp [sum_ite_irrel,Fintype.sum_prod_type,cash]

theorem covered (F : Board P col ty r x) (w : W) (z : Location C D A Z) :
    ∃ c ∈ P.kept w, z ∈ F.bundle w c ∪ P.portion w c := by
  rcases z with ⟨c,d,a⟩|z
  · by_cases use : c ∈ P.kept w
    · exact ⟨c,use,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩
    obtain ⟨i,hi⟩ := P.cover w c use d a
    exact ⟨i,(P.use w i (P.assign w i _ hi).1).2,mem_union_right _ hi⟩
  rcases F.coverZ w z with ⟨i,hi,hz⟩|⟨i,hi⟩
  · exact ⟨i,hi,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  · exact ⟨i,(P.use w i (P.assign w i _ hi).1).2,mem_union_right _ hi⟩

omit [Fintype C] in
theorem Valid.sender [Nonempty A] (h : Valid F q J u)
    (budget : Budget (Fintype.card D) (Fintype.card A) x gap lim price)
    (w : W) (c : C)
    (freq : P.active w c → ∃ bad : Finset D, Fintype.card D < 2*gap*bad.card ∧
      ∀ d ∈ bad, ¬Holds (decode col q J) (q c d)) :
    (trace J ∩ F.part w c).card + (∑ d, ∑ a, coin J u c d a) +
      (∑ z ∈ P.portion w c, cash J u z) ≤ s c := by
  by_cases hit : ∃ z ∈ P.portion w c, cash J u z ≠ 0
  · obtain ⟨z,hz,ne⟩ := hit
    obtain ⟨active,mark⟩ := P.assign w c z hz
    let i : {c // V c} := ⟨c,(P.use w c active).1⟩
    obtain ⟨bad,many,fail⟩ := freq active
    have low (d : D) (hd : d ∈ bad) :
        4*(∑ a, coin J u c d a) + Fintype.card A ≤ 4*F.value c d := by
      rw [coin_sum J u i]
      rcases Board.split h.safe i d with ⟨_|j,read⟩|small|contr
      · exact False.elim (ne (h.unmarked i d read _ mark))
      · exact False.elim (fail d hd (reads h.safe i d j read))
      · have : 100*(seen J i d).card ≤ 4*Fintype.card A := small
        have := F.large c d
        omega
      exact False.elim (contr h.bal)
    have each (d : D) : 4*(∑ a, coin J u c d a) +
        (if d ∈ bad then Fintype.card A else 0) ≤ 4*F.value c d := by
      split
      · exact low d (by assumption)
      · have := h.le c d
        omega
    have tots := sum_le_sum (s := univ) (fun d _ => each d)
    rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter (fun d => d ∈ bad),sum_const,nsmul_eq_mul] at tots
    simp only [filter_mem_eq_inter,univ_inter,Nat.cast_id] at tots
    have base := F.subtotal c
    have sec : (trace J ∩ F.part w c).card ≤ x :=
      (card_le_card inter_subset_right).trans (F.part_le w c)
    have aux : ∑ z ∈ P.portion w c, cash J u z ≤ 4*price := by
      apply le_trans (sum_le_sum (fun z _ => h.cash_le z))
      rw [sum_const,nsmul_eq_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (P.small w c)
    have pay : 4*(x+4*price) ≤ bad.card*Fintype.card A := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by decide : 0<2) budget.pos)
      calc
        _ = 8*gap*(x+4*price) := by ring
        _ ≤ _ := budget.pay
        _ ≤ (2*gap*bad.card)*Fintype.card A := Nat.mul_le_mul_right _ many.le
        _ = _ := by ring
    omega
  · have zero : ∑ z ∈ P.portion w c, cash J u z = 0 :=
      sum_eq_zero fun z hz => Classical.byContradiction fun ne => hit ⟨z,hz,ne⟩
    rw [zero,add_zero]
    exact h.unit_le w c

theorem Valid.upper [Nonempty A] (h : Valid F q J u)
    (budget : Budget (Fintype.card D) (Fintype.card A) x gap lim price)
    (w : W) (freq : ∀ c, P.active w c → ∃ bad : Finset D,
      Fintype.card D < 2*gap*bad.card ∧ ∀ d ∈ bad, ¬Holds (decode col q J) (q c d)) :
    J.card + ∑ p, ∑ a, u p a ≤ t := by
  let cover (c : C) := F.bundle w c ∪ P.portion w c
  rw [total_cash]
  rw [←P.total w]
  have first : ∑ z, cash J u z ≤ ∑ z, ∑ c ∈ P.kept w,
      if z ∈ cover c then cash J u z else 0 := by
    apply sum_le_sum
    intro z _
    obtain ⟨c,hc,hz⟩ := F.covered w z
    have hu : z ∈ cover c := hz
    exact (if_pos hu).symm.le.trans (single_le_sum (f := fun i =>
      if z ∈ cover i then cash J u z else 0) (fun _ _ => Nat.zero_le _) hc)
  rw [sum_comm] at first
  apply first.trans
  apply sum_le_sum
  intro c _
  have aux := h.sender budget w c (freq c)
  rw [←bundle_sum] at aux
  rw [←sum_filter (fun z => z ∈ cover c)]
  have he : univ.filter (fun z => z ∈ cover c) = cover c := by ext; simp
  rw [he]
  unfold cover
  exact (Nat.le_add_right _ (∑ z ∈ F.bundle w c ∩ P.portion w c, cash J u z)).trans
    (sum_union_inter.le.trans aux)
end Board

end
end Slots
