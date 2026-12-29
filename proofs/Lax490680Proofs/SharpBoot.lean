/-
Combining slot realization, the probability estimate on actual vertices
and the density bound. The resulting order and hitting guarantee use
the same physical vertex count, including all repeated labels.
-/
import Lax490680Proofs.VolEqui
import Lax490680Proofs.VolSeed
import Lax490680Proofs.SharpFinish
import Lax490680Proofs.SlotResult

namespace Lax490680Proofs

namespace Slots
open scoped Classical

theorem finish {A Y P X : Type} [Fintype A] [Fintype Y] [Fintype P] [Fintype X]
    {γ c : ℝ} {v y s L k B Z M x : ℕ} {col : A → Y} {ty : X → Y}
    (b : BlockSize γ v (Fintype.card A) (Fintype.card Y) s)
    (base : Stock A Y col s L Finset.Nonempty)
    (e : Equi ty x)
    (f : FrameSize γ v y (Fintype.card A) (Fintype.card Y) k (Fintype.card P) x)
    (F : Frame A Y P X col ty s L k) (low : F.Low B v 0 v y Z)
    (hz : Z ≤ v^M) (hc : 0 < c) (reserve : (1+2*γ)*(2*c) ≤ 1) :
    Nested.Unpadded c (rate B v M / 2) k := by
  obtain ⟨V,fi,G,ord,val,hit⟩ := F.finish low base hz (e.listSize b f)
    (by rw [e.card]; exact f.bounds b)
  rw [e.card] at ord hit
  exact f.finish b G hc reserve ord val hit

/-- Interface at the bottom of the recursion. -/
theorem Result.finish {Q : Type} [Fintype Q] {γ c : ℝ} {d y s k B Z M : ℕ}
    (ans : Result (id : Q → Q) s (2^d) B (1000*d) 0 (1000*d) y Z k γ)
    (b : BlockSize γ (1000*d) (Fintype.card Q) (Fintype.card Q) s)
    (base : Stock Q Q id s (2^d) Finset.Nonempty)
    (hz : Z ≤ (1000*d)^M) (hc : 0 < c) (reserve : (1+2*γ)*(2*c) ≤ 1) :
    Nested.Unpadded c (rate B (1000*d) M / 2) k := by
  obtain ⟨P,X,fp,fx,ty,x,e,f,pair⟩ := ans
  obtain ⟨F,low⟩ := pair false
  exact Slots.finish b base e f F low hz hc reserve

end Slots
