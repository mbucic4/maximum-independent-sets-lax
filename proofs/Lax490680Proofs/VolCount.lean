/-
Equitable coloring and counts for exactly the types created by growing,
bundling, and opening. All volume formulas count the four copies of
each promoted position, even on repeated promotions.
-/
import Lax490680Proofs.VolEqui
import Lax490680Proofs.CapGraph

namespace Lax490680Proofs

namespace Slots
open Finset ShortClauses
open scoped Classical
noncomputable section

namespace Vol
variable {U R A Y C K P X I : Type} [Fintype U] [Fintype R] [Fintype A]
  [Fintype Y] [Fintype C] [Fintype K] [Fintype P] [Fintype X] [Fintype I]
  {V : U → Prop} {W : C → Prop} {col : A → Y} {a x : ℕ}

abbrev innerTag (V : U → Prop) (R : Type) (col : A → Y) : Gate V R A → Y :=
  fun x => col x.2.2.1

abbrev growthTag (V : U → Prop) (R : Type) (col : A → Y) : Growth V R A → Y :=
  Sum.elim (col ∘ Prod.snd) (innerTag V R col)

theorem left_count (V : U → Prop) :
    Fintype.card {u // ¬V u} = Fintype.card U - Fintype.card {u // V u} := by
  have := Fintype.card_subtype_compl V
  exact this

theorem latent_count (V : U → Prop) (R : Type) [Fintype R] :
    Fintype.card (Latent V R) =
      (Fintype.card U - Fintype.card {u // V u}) * Fintype.card R := by
  rw [Fintype.card_prod,left_count]

theorem gate_count (V : U → Prop) (R A : Type) [Fintype R] [Fintype A] :
    Fintype.card (Gate V R A) =
      Fintype.card {u // V u} * Fintype.card R * Fintype.card A * 4 := by
  simp only [Gate,Fintype.card_prod,Label,Fintype.card_option,Fintype.card_fin]
  ring

theorem growth_count (V : U → Prop) (R A : Type) [Fintype R] [Fintype A] :
    Fintype.card (Growth V R A) =
      Fintype.card A * Fintype.card R * (Fintype.card U+3*Fintype.card {u // V u}) := by
  have h : Fintype.card {u // V u} ≤ Fintype.card U := Fintype.card_subtype_le _
  rw [Fintype.card_sum,Fintype.card_prod,latent_count,gate_count]
  rw [show Fintype.card U+3*Fintype.card {u // V u} =
    Fintype.card U-Fintype.card {u // V u}+4*Fintype.card {u // V u} by omega]
  ring

omit [Fintype Y] in
theorem gate_color (e : Equi col a) (V : U → Prop) (R : Type) [Fintype R] :
    ∃ b, Equi (innerTag V R col) b :=
  ⟨_,((e.right Label).left R).left {u // V u}⟩

omit [Fintype Y] in
theorem growth_color (e : Equi col a) (V : U → Prop) (R : Type) [Fintype R] :
    ∃ b, Equi (growthTag V R col) b := by
  obtain ⟨b,h⟩ := gate_color e V R
  exact ⟨_, (e.left (Latent V R)).sum h⟩

theorem terminal_count (e : Equi col a) (V : U → Prop) (R I : Type)
    [Fintype R] [Fintype I] :
    ∃ b, Equi (innerTag V R col ∘ (Prod.snd : I × Gate V R A → Gate V R A)) b ∧
      Fintype.card (I × Latent V R)*Fintype.card A + Fintype.card Y * b =
        Fintype.card I * Fintype.card (Growth V R A) ∧
      Fintype.card (I × Latent V R) = Fintype.card I *
        ((Fintype.card U - Fintype.card {u // V u}) * Fintype.card R) := by
  obtain ⟨b,h⟩ := gate_color e V R
  refine ⟨_,h.left I,?_,by rw [Fintype.card_prod,latent_count]⟩
  rw [← (h.left I).card]
  simp only [Growth,Latent,Fintype.card_prod,Fintype.card_sum]
  ring

abbrev exterior (V : U → Prop) (R : Type) (W : C → Prop) (P K A X : Type) :=
  (Latent W P × Gate V R A) ⊕ Output W P (Growth V R A) (K × X)

abbrev outerTag (V : U → Prop) (R : Type) (W : C → Prop) (P K : Type)
    (col : A → Y) (ty : X → Y) : exterior V R W P K A X → Y :=
  Sum.elim (innerTag V R col ∘ Prod.snd) (shade W P (growthTag V R col) (ty ∘ Prod.snd))

omit [Fintype Y] in
theorem outer_color {ty : X → Y} (e : Equi col a) (h : Equi ty x)
    (V : U → Prop) (R : Type) [Fintype R] (W : C → Prop) (P K : Type)
    [Fintype P] [Fintype K] :
    ∃ b, Equi (outerTag V R W P K col ty) b := by
  obtain ⟨b,g⟩ := gate_color e V R
  obtain ⟨d,r⟩ := growth_color e V R
  obtain ⟨_,m⟩ := gate_color r W P
  exact ⟨_, (g.left (Latent W P)).sum (m.sum (h.left K))⟩

theorem fall_count {ty : X → Y} (e : Equi col a) (h : Equi ty x)
    (V : U → Prop) (R : Type) [Fintype R] (W : C → Prop) (P K : Type)
    [Fintype P] [Fintype K] :
    ∃ b, Equi (outerTag V R W P K col ty) b ∧
      Fintype.card (Latent W P × Latent V R) * Fintype.card A + Fintype.card Y * b =
        (Fintype.card C+3*Fintype.card {c // W c})*Fintype.card P*
          Fintype.card (Growth V R A)+Fintype.card K*Fintype.card Y*x ∧
      Fintype.card (Latent W P × Latent V R) =
        ((Fintype.card C-Fintype.card {c // W c}) * Fintype.card P) *
          ((Fintype.card U-Fintype.card {u // V u}) * Fintype.card R) := by
  obtain ⟨b,eq⟩ := outer_color e h V R W P K
  refine ⟨b,eq,?_,by rw [Fintype.card_prod,latent_count,latent_count]⟩
  rw [← eq.card]
  simp only [exterior,Output,Growth,Latent,Gate,Label,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_option,Fintype.card_fin,left_count W,h.card]
  have low : Fintype.card {c // W c} ≤ Fintype.card C := Fintype.card_subtype_le _
  rw [show Fintype.card C+3*Fintype.card {c // W c} =
    Fintype.card C-Fintype.card {c // W c}+4*Fintype.card {c // W c} by omega]
  ring

end Vol

end
end Slots
