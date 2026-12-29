import Lax490680Proofs.SlotMapper
import Lax490680Proofs.SlotRates

namespace Lax490680Proofs

open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots

open Nested.Numbers
theorem rise_room {v w : ℕ} (large : 20 ≤ v) (hw : w ≤ 2^v) :
    2*(16*v)*(2*2^(8*v))*w^4*(1000*(16*v)) ≤ 2^(15*v) := by
  calc
    _ ≤ 2*2^v*(2*2^(8*v))*(2^v)^4*(2^10*2^v) := by
      have := scale16 v large
      gcongr; norm_num
    _ ≤ _ := by
      rw [show 2*2^v = 2^(v+1) by rw [pow_succ,Nat.mul_comm],
        show 2*2^(8*v) = 2^(8*v+1) by rw [pow_succ,Nat.mul_comm 2]]
      rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
      exact mono (by omega)

open Nested

variable {C D A R : Type} [Fintype C] [Fintype D] [Fintype A] [Fintype R]
variable {s L v e B : ℕ}

def dirIn (C : Type) [Fintype C] : Directory Unit C C C where
  holder _ c t := c = t
  tags t := {t}
  request _ J := univ \ J
  sparse t := by simp
  covers s J t := by simp

def mapIn (C D A : Type) [Fintype C] [Fintype D] [Fintype A] :
    Mapper (dirIn C) D A Empty A (Fintype.card D) where
  tile z := z.elim Prod.fst Empty.elim
  piece z := z.elim (fun p => p.2.2) Empty.elim
  root := id
  addr := Function.Embedding.refl _
  core _ _ _ := rfl
  place _ _ _ := rfl
  fixed _ _ _ := Iff.rfl
  size := by
    intro n i
    refine ⟨univ.image (fun d : D => Sum.inl (n,d,i)),card_image_le.trans (card_univ.le),?_⟩
    rintro (⟨c,d,a⟩|u) h e
    · change n ∈ ({c} : Finset C) at h
      obtain rfl := mem_singleton.mp h
      change a = i at e
      exact mem_image.mpr ⟨d,mem_univ _,by rw [e]⟩
    · exact u.elim

def allowance (v : ℕ) := 2^(8*v-3)
def raisedValue (B v s : ℕ) := (2^(16*v)-2*2^(8*v))*((2^(16*v))^B)*s

theorem coverage {S T N I : Type} [Fintype S] [Fintype T] [Fintype N] [Fintype I]
    {k cost t : ℕ} (p : Directory S C T N) (b : Roster C R Unit) (g : Quota C)
    (m : Marking R N I k cost) (ne : Nonempty (Record (p.data b g m)))
    (ts : 1 ≤ t) (es : 69360 ≤ e)
    (small : Fintype.card S ≤ 2^t) (units : Fintype.card C = 2^t)
    (rows : Fintype.card R ≤ 2^t) (tiles : Fintype.card T ≤ 2^(3*t))
    (names : Fintype.card N ≤ 2^(3*t)) (mesh : Fintype.card I ≤ 2^t) :
    Nonempty (Check C (Record (p.data b g m)) Record.active (toll t) (((2^t)^6)^e)) := by
  have B : 2^t ≤ ((2:ℕ)^t)^6 := by rw [←pow_mul]; exact mono (by omega)
  have a : Fintype.card T * Fintype.card I ≤ ((2:ℕ)^t)^6 :=
    (Nat.mul_le_mul tiles mesh).trans (by rw [←pow_add,←pow_mul]; exact mono (by omega))
  have bnd : Fintype.card N * Fintype.card I + 1 ≤ ((2:ℕ)^t)^6 := by
    have d := Nat.mul_le_mul names mesh
    exact (plus _ _ (d.trans_eq (pow_add _ _ _).symm) (Nat.one_le_pow _ _ (by positivity))).trans
      (by rw [←pow_mul]; exact mono (by omega))
  have check := test_at (τ := t) le_rfl es
  exact check _ _ _ _ _ _ ne ((show 2 ≤ 2^t by simpa using mono ts).trans B)
    (small.trans B) (units.le.trans B) (rows.trans B)
    (by simpa only [Fintype.card_prod] using a) (by simpa only [Fintype.card_option,Fintype.card_prod] using bnd)

end Slots
end
