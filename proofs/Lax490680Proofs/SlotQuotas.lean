/-
Only a pair of successive targets is needed on either leg. Inside a
block one altered unit is retained. On descent the two parent versions
may have different quota groups but share all physical counts.
-/
import Lax490680Proofs.PlaceRows

import Lax490680.Quotas

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section

namespace Nested.Quota
variable {C D : Type} [Fintype C] (g : Quota C)

theorem weighted {A : Finset C} (h : g.admissible A) (s : C → ℕ)
    (u v : ℕ) (upper : ∀ c ∈ g.group, s c = u) (lower : ∀ c ∉ g.group, s c = v) :
    (∑ c ∈ A, s c) = g.high*u + g.low*v := by
  have eq : A = (g.group ∩ A) ∪ (A \ g.group) := by ext; simp; tauto
  have dis : Disjoint (g.group ∩ A) (A \ g.group) := by
    exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (mem_inter.mp x).1
  conv_lhs => rw [eq,sum_union dis]
  rw [sum_congr rfl (fun c q => upper c (mem_inter.mp q).1),
    sum_congr (s₁ := A \ g.group) rfl (fun c q => lower c (mem_sdiff.mp q).2),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,h.1,h.2]

theorem lengths : g.high + g.low = Fintype.card C - 2*g.h := by
  have := g.first
  have := g.other
  unfold high low
  omega

/-- Remainder split, including the case that all child values must be
the larger one for the parent's second version. -/
theorem split (C : Type) [Fintype C] (h k : ℕ) (room : 2*h < Fintype.card C) :
    ∃ choice : Bool → Quota C, (∀ b, (choice b).h = h) ∧
      ∀ j : Bool, ∀ A, (choice j).admissible A →
        (∑ c ∈ A, (k / (Fintype.card C - 2*h) + (decide (c ∈ (choice j).group)).toNat)) =
        k + j.toNat := by
  let d := Fintype.card C - 2*h
  have hd : 0 < d := Nat.sub_pos_of_lt room
  have small := Nat.mod_lt k hd
  have pick (j : Bool) : ∃ t : Quota C, t.h = h ∧ t.high = k%d + j.toNat := by
    have vv : j.toNat ≤ 1 := by cases j <;> decide
    have bound : h + (k%d + j.toNat) ≤ (univ : Finset C).card := by
      rw [card_univ]
      unfold d at *
      omega
    obtain ⟨I,_,eq⟩ := exists_subset_card_eq bound
    have fit : I.card+h ≤ Fintype.card C := by unfold d at *; omega
    exact ⟨⟨I,h,by omega,fit⟩,rfl,by simp [high,eq]⟩
  choose choice hh high using pick
  refine ⟨choice,hh,?_⟩
  intro j J hJ
  rw [(choice j).weighted hJ _ (k/d+1) (k/d) (fun c h => by simp [d,h])
    (fun c h => by simp [d,h])]
  have l : (choice j).high + (choice j).low = d := by rw [lengths,hh]
  calc
    _ = ((choice j).high+(choice j).low) * (k/d) + (choice j).high := by ring
    _ = k + j.toNat := by rw [l,high,← Nat.add_assoc,Nat.div_add_mod]

/--
---
conclusion: Lax490680.Quotas.split
---
The larger group has size $h$ plus the remainder upon division by
$T-2h$, with one more unit for the second target.
-/
theorem two_targets (C : Type) [Fintype C] (h k : ℕ) (room : 2*h < Fintype.card C) :
    ∃ G : Bool → Finset C, (∀ j, h ≤ (G j).card ∧ (G j).card+h ≤ Fintype.card C) ∧
      ∀ j : Bool, ∀ A : Finset C,
        (G j ∩ A).card = (G j).card - h →
        (A \ G j).card = Fintype.card C - (G j).card - h →
        (∑ c ∈ A, (k / (Fintype.card C - 2*h) + (decide (c ∈ G j)).toNat)) = k + j.toNat := by
  obtain ⟨g,eq,total⟩ := split C h k room
  refine ⟨fun j => (g j).group, fun j => by
    simpa only [eq] using And.intro (g j).first (g j).other, ?_⟩
  intro j A l r
  exact total j A ⟨by simpa only [high,eq] using l, by simpa only [low,eq] using r⟩

theorem select (C : Type) [Fintype C] (h k : ℕ) (room : 2*h < Fintype.card C) :
    ∃ choice : Bool → Quota C, (∀ b, (choice b).h = h) ∧
      ∀ j : Bool, ∀ A, (choice j).admissible A →
        (∑ c ∈ A, (k / (Fintype.card C - 2*h) + (decide (c ∈ (choice j).group)).toNat)) =
        k + j.toNat := by
  obtain ⟨G,sz,total⟩ := Lax490680.Quotas.split C h k room
  exact ⟨fun j => ⟨G j,h,(sz j).1,(sz j).2⟩,fun _ => rfl,
    fun j A ok => total j A ok.1 ok.2⟩

def branch [Nonempty D] (j : Bool) (c : C) (d : D) : Bool :=
  if c ∈ g.group ∧ d = Classical.arbitrary D then j else false

theorem regular [Nonempty D] (sender : C → Prop) (h : ∀ c ∈ g.group, sender c) :
    ∀ j c (d : D), ¬sender c → g.branch j c d = false := by
  intro j c d hc
  simp [branch,mt (h c) hc]

theorem raised [Fintype D] [Nonempty D] (one : g.high = 1) (s : ℕ) (large : 0 < s)
    (j : Bool) (A : Finset C) (h : g.admissible A) :
    (∑ c ∈ A, ∑ d : D, (s - (g.branch j c d).toNat)) =
      (Fintype.card C - 2*g.h) * Fintype.card D * s - j.toNat := by
  let T := Fintype.card D*s
  have lower (c : C) (hc : c ∉ g.group) :
      (∑ d : D, (s - (g.branch j c d).toNat)) = T := by
    simp [branch,hc,T]
  have upper (c : C) (hc : c ∈ g.group) :
      (∑ d : D, (s - (g.branch j c d).toNat)) = T - j.toNat := by
    have le (d : D) (_ : d ∈ univ) : (g.branch j c d).toNat ≤ s := by
      cases g.branch j c d <;> simp; omega
    rw [sum_tsub_distrib _ le]
    have eq (d : D) : (g.branch j c d).toNat = if d = Classical.arbitrary D then j.toNat else 0 := by
      unfold branch
      by_cases e : d = Classical.arbitrary D <;> simp [e,hc]
    simp only [eq,sum_ite_eq',mem_univ,↓reduceIte,sum_const,smul_eq_mul,card_univ,T]
  rw [g.weighted h _ _ _ upper lower,←g.lengths,one,Nat.mul_assoc,Nat.add_mul,one_mul,one_mul]
  have ht : 0 < T := Nat.mul_pos Fintype.card_pos large
  have v : j.toNat ≤ 1 := by cases j <;> decide
  unfold T at *
  omega

end Nested.Quota
end
