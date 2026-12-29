/-
At the terminal step no layouts remain to be amplified. Bundle a common
number of independent growing frames and use the exact two-target
rounding rule. The same counts serve both choices of k and k+1.
-/
import Lax490680Proofs.SlotResult
import Lax490680Proofs.SharpBundle

namespace Lax490680Proofs

namespace Slots
open Finset
open scoped Classical
noncomputable section

theorem terminal {γ : ℝ} {a s v y k B L i v₀ Z : ℕ}
    {U D A Y : Type} [Fintype U] [Fintype D] [Fintype A] [Fintype Y]
    {V : U → Prop} {col : A → Y} {bad : Finset A → Prop}
    (d : Lifted col s L B v bad V D)
    (b : BlockSize γ v (Fintype.card A) (Fintype.card Y) s) (h : Equi col a)
    (law : Law bad B v₀ v) (hv : 256 ≤ v) (hb : 1 ≤ B)
    (big : 1000000000*(B+1) ≤ v) (height : v^8 ≤ y) (low : 2^y ≤ k) (high : k < 2^(y+1))
    (small : y ≤ v^10) (stop : y ≤ Z+v) : Result col s L B v₀ i v y Z k γ := by
  let S := raisedValue B v s
  have room : 64*(B+1)*v ≤ v^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨tc,few⟩ := Vol.last b d.units d.copies d.count height low high room
  let I := Fin (k/S+1)
  have size : Fintype.card I = k/S+1 := Fintype.card_fin _
  obtain ⟨x,eq,sz⟩ := Vol.terminal b d.units d.copies d.count h height low high
    (I := I) (by rw [size]; exact tc)
  refine ⟨I × Latent V D,I × Gate V D A,inferInstance,inferInstance,
    Vol.innerTag V D col ∘ Prod.snd,x,eq,sz,?_⟩
  intro j
  obtain ⟨f,add⟩ := tc.versions I size j
  choose G good using d.inside
  let H := fun n : I => G (f n)
  refine ⟨Frame.bundle H add,Frame.bundle_low H add law hv hb d.units
    (by rw [d.units,d.copies]) small stop (size.le.trans few) ?_⟩
  intro n E ok
  obtain ⟨J,U,h,_,_⟩ := good (f n) E ok ∅ (by simp)
  exact ⟨J,U,h⟩

end
end Slots
