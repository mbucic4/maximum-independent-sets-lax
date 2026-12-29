import Lax490680Proofs.SharpReady
import Lax490680Proofs.SlotRise
import Lax490680Proofs.CapRise

namespace Lax490680Proofs

open Finset
open scoped Classical
noncomputable section
namespace Slots
open Nested.Numbers

variable {Y A : Type} [Fintype A] [Fintype Y]
    {col : A → Y} {s L B C D E e v₀ i v : ℕ} {bad : Finset A → Prop}
    {base : Stock A Y col s L bad} {γ : ℝ}

theorem Ready.raise (u : Settings B C D E e) (b : Ready base γ B C D E v₀ i v) :
    ∃ (U R : Type) (_ : Fintype U) (_ : Fintype R) (V : U → Prop)
      (new : Stock (Growth V R A) Y (Vol.growthTag V R col)
        (raisedValue B v s) (allowance v) (faulty V R (allowance v) bad)),
      Lifted col s L B v bad V R ∧ Ready new γ B C D E v₀ (i+1) (C*v) := by
  let U := Fin (2^(16*v))
  let R := Fin ((2^(16*v))^B)
  have units : Fintype.card U = 2^(16*v) := Fintype.card_fin _
  have cores : Fintype.card R = (2^(16*v))^B := Fintype.card_fin _
  have scale := b.big.pos
  have large := b.size.large
  have many := b.size.vertices
  have colors := b.size.colors
  have sp := b.size.abundant
  let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨W,V,P,count,test⟩ := inside (A := A) (B := B) (v := v) (s := s)
    (R := Fin (2^(15*v))) (by omega) u.large (by omega) b.cost (by omega)
    (b.size.sites.trans (mono (by omega))) units cores (Fintype.card_fin _)
  have pay := inside_budget u.scale scale b.price
  rw [←cores] at pay
  obtain ⟨a,eq⟩ := b.equi
  obtain ⟨new,openOne⟩ := P.build base pay test (eq.balanced colors) (by omega)
  have got : Lifted col s L B v bad V R := ⟨units,cores,count,openOne⟩
  exact ⟨U,R,_,_,V,new,got,b.advance u got new⟩

end Slots
end
