import Lax490680Proofs.CapMachine
import Lax490680Proofs.VolFinal
import Lax490680Proofs.SampleExposed

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses ShortClauses.Frequencies
open scoped Classical
noncomputable section

open Board
variable {C W D A Y : Type} {V : C → Prop} {s L t M price gap lim : ℕ}
    {col : A → Y} {bad : Finset A → Prop} [Fintype C] [Fintype D] [Fintype A]
namespace Inner
variable (R : Inner C W D A V s L t M price) (base : Stock A Y col s L bad)


def colour (col : A → Y) : Gate V D A → Y := fun x => col x.2.2.1

def stack (large : Fintype.card A ≤ 3*(s-1)) (b : Bool) :
    Board (R.plan b) col Empty.elim s 0 where
  graph := ⊥
  touch := fun _ _ _ _ => False
  proper z := nomatch z
  colored z := nomatch z
  body c d := base.graph (R.branch b c d)
  color _ _ := base.proper _
  value c d := s-(R.branch b c d).toNat
  plain c h d := by rw [R.plain b c h]; rfl
  size _ _ := base.cap _
  large c d := by
    cases R.branch b c d <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  subtotal _ := le_rfl
  part _ _ := ∅
  part_le _ _ := by simp
  coverZ _ z := nomatch z
  upper := by
    intro w c I safe u one amount clean
    have ee : ∀ J : Finset Empty, J.card = 0 := by
      intro J; exact Nat.eq_zero_of_le_zero (card_le_univ J)
    rw [ee,zero_add]
    exact sum_le_sum (s := univ) (fun d _ => amount d)

def narrow (F : Frame A Y (Latent V D) (Output V D A Empty) col
    (shade V D col Empty.elim) s L t) :
    Frame A Y (Latent V D) (Gate V D A) col (colour col) s L t where
  graph := F.graph.comap Sum.inl
  touch x := F.touch (.inl x)
  proper _ _ := F.proper _ _
  colored _ _ _ := F.colored _ _ _
  upper := by
    intro I safe u one score clean
    have ok : Safe F.graph (I.image Sum.inl) := by
      intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact safe i hi j hj
    rw [←card_image_of_injective I (Sum.inl_injective (β := Empty))]
    refine F.upper _ ok u one score ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact clean i hi

end Inner

end
end Slots
