/-
Typed interface from actual promotion and opening shapes to all scalar
invariants. Counts of senders enter as cardinalities of filtered finsets.
-/
import Lax490680Proofs.VolCount
import Lax490680Proofs.VolTerminal
import Lax490680Proofs.VolFall

namespace Lax490680Proofs

namespace Slots.Vol
open Finset
open scoped Classical
noncomputable section

variable {γ : ℝ} {a s v w y y' k z r τ H x B : ℕ}
    {U R A Y C K P X I : Type} [Fintype U] [Fintype R] [Fintype A]
    [Fintype Y] [Fintype C] [Fintype K] [Fintype P] [Fintype X] [Fintype I]
    {V : U → Prop} {W : C → Prop} {col : A → Y}
    (b : BlockSize γ v (Fintype.card A) (Fintype.card Y) s)
    (ht : Fintype.card U = 2^(16*v)) (hd : Fintype.card R = (2^(16*v))^B)
    (hp : (univ.filter V).card = 2^(15*v))

theorem sender_count {n : ℕ} (h : (univ.filter V).card = n) :
    Fintype.card {u // V u} = n := by rwa [Fintype.card_subtype]

include b ht hd hp

theorem limits :
    2^(16*v) ≤ Fintype.card (Growth V R A) ∧
      Fintype.card (Growth V R A) ≤ 2^(20*(B+1)*v) := by
  have large := b.scale
  rw [growth_count,ht,hd,sender_count hp]
  constructor
  · have u : 1 ≤ Fintype.card A := by have := b.vertices; have := b.colors; omega
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos u (by positivity)))
  · have le : 2^(16*v)+3*2^(15*v) ≤ 4*2^(16*v) := by
      have := power (15*v) (show 15*v ≤ 16*v by omega)
      omega
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ b.sites) le).trans
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add,← pow_add,← pow_add]
    apply power
    nlinarith [Nat.div_le_self v 10]

theorem grow (jump : 320*(B+1)*v ≤ w) :
    BlockSize γ w (Fintype.card (Growth V R A)) (Fintype.card Y)
      ((2^(16*v)-2*2^(8*v))*((2^(16*v))^B)*s) :=
  b.next ht (B := B) (hd.trans (congrArg (·^B) ht.symm)) (sender_count hp)
    (H:=2^(8*v)) rfl (growth_count _ _ _) (by rw [ht,hd]) jump

theorem last (height : v^8 ≤ y) (low : 2^y ≤ k) (high : k < 2^(y+1))
    (room : 64*(B+1)*v ≤ v^2) :
    let S := (2^(16*v)-2*2^(8*v))*((2^(16*v))^B)*s
    TerminalCount k S (k/S+1) ∧ k/S+1 ≤ 2^(y+1) :=
  b.last ht (B := B) (hd.trans (congrArg (·^B) ht.symm)) (sender_count hp)
    (H:=2^(8*v)) rfl (growth_count _ _ _) (by rw [ht,hd]) height low high room

theorem terminal (e : Equi col a) (height : v^8 ≤ y)
    (low : 2^y ≤ k) (high : k < 2^(y+1))
    (tc : TerminalCount k ((2^(16*v)-2*2^(8*v))*((2^(16*v))^B)*s) (Fintype.card I)) :
    ∃ b, Equi (innerTag V R col ∘ (Prod.snd : I × Gate V R A → Gate V R A)) b ∧
      FrameSize γ v y (Fintype.card A) (Fintype.card Y) k
        (Fintype.card (I × Latent V R)) b := by
  obtain ⟨d,color,total,cores⟩ := terminal_count e V R I
  exact ⟨d,color,b.terminal ht (B := B) (hd.trans (congrArg (·^B) ht.symm)) (sender_count hp)
    (H:=2^(8*v)) rfl (growth_count _ _ _) (by rw [ht,hd]) height low high tc total cores⟩

omit hd in
theorem fall {ty : X → Y} (e : Equi col a) (h : Equi ty x)
    (child : FrameSize γ w y' (Fintype.card (Growth V R A)) (Fintype.card Y)
      z (Fintype.card P) x)
    (height : v^8 ≤ y) (low : 2^y ≤ k) (high : k < 2^(y+1))
    (vr : 2*v ≤ r) (big : 10*v ≤ τ) (jump : 16*r ≤ w)
    (hT : Fintype.card C = 2^τ) (hK : Fintype.card K = 2^(τ+2*r))
    (hm : (univ.filter W).card = 2^(τ-10*v)) (hh : H = 2^(τ-r/2))
    (grants : 2*H < Fintype.card C) (target : z = k / (Fintype.card C-2*H)) :
    ∃ b, Equi (outerTag V R W P K col ty) b ∧
      FrameSize γ v y (Fintype.card A) (Fintype.card Y) k
        (Fintype.card (Latent W P × Latent V R)) b := by
  obtain ⟨d,color,total,cores⟩ := fall_count e h V R W P K
  exact ⟨d,color,FrameSize.fall b child height low high ht (sender_count hp)
    (growth_count _ _ _) vr big jump hT hK (sender_count hm) hh grants target total cores⟩

end
end Slots.Vol
