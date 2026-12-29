/-
Slot substitution. We keep the old exterior and every new exterior
vertex and expose the smaller slot positions. All old contacts persist.
-/
import Lax490680Proofs.VolFinal

namespace Lax490680Proofs

namespace Slots.Frame
open Finset Gather
open scoped Classical
noncomputable section

variable {A Y P X : Type} [Fintype A] [Fintype P]
  {col : A → Y} {ty : X → Y} {s L t : ℕ}
  {Q Z : Type} [Fintype Q] [Fintype X] {tag : Z → Y} {M k : ℕ}

def inside (E : Finset ((Q×P) ⊕ ((Q×X)⊕Z))) (q : Q) : Finset (P⊕X) :=
  univ.filter (fun y => (Sum.elim (fun p => .inl (q,p)) (fun x => .inr (.inl (q,x))) y) ∈ E)

def above [Fintype Z] (E : Finset ((Q×P) ⊕ ((Q×X)⊕Z)))
    (bad : Finset (P⊕X) → Prop) : Finset (Q⊕Z) :=
  univ.filter (Sum.elim (fun q => bad (inside E q)) (fun z => .inr (.inr z) ∈ E))

@[simp] theorem above_left [Fintype Z] {E : Finset ((Q×P) ⊕ ((Q×X)⊕Z))}
    {bad : Finset (P⊕X) → Prop} {q : Q} : .inl q ∈ above E bad ↔ bad (inside E q) :=
  mem_filter.trans (and_iff_right (mem_univ _))

@[simp] theorem above_right [Fintype Z] {E : Finset ((Q×P) ⊕ ((Q×X)⊕Z))}
    {bad : Finset (P⊕X) → Prop} {z : Z} : .inr z ∈ above E bad ↔ .inr (.inr z) ∈ E :=
  mem_filter.trans (and_iff_right (mem_univ _))

variable (F : Frame ((P×A)⊕X) Y Q Z (Sum.elim (col ∘ Prod.snd) ty) tag t M k)
  (G : Frame A Y P X col ty s L t)

private def opened : SimpleGraph ((Q×X)⊕Z) where
  Adj
    | .inl (q,x), .inl (q',y) => q = q' ∧ G.graph.Adj x y
    | .inl (q,x), .inr z => F.touch z q (.inr x)
    | .inr z, .inl (q,x) => F.touch z q (.inr x)
    | .inr z, .inr z' => F.graph.Adj z z'
  symm := by
    constructor
    rintro (⟨q,x⟩|z) (⟨q',y⟩|z') h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    constructor
    rintro (⟨q,x⟩|z) h
    · exact h.2.ne rfl
    · exact h.ne rfl

private def contacts : ((Q×X)⊕Z) → Q×P → A → Prop
  | .inl (q,x), (q',p), a => q = q' ∧ G.touch x p a
  | .inr z, (q,p), a => F.touch z q (.inl (p,a))

def openSlots [Fintype Z] : Frame A Y (Q×P) ((Q×X)⊕Z) col (Sum.elim (ty ∘ Prod.snd) tag) s L k where
  graph := opened F G
  touch := contacts F G
  proper := by
    rintro (⟨q,x⟩|z) (⟨q',y⟩|z') e
    · exact G.proper _ _ e.2
    · exact (F.colored _ _ (.inr x) e).symm
    · exact F.colored _ _ (.inr y) e
    · exact F.proper _ _ e
  colored := by
    rintro (⟨q,x⟩|z) ⟨q',p⟩ a e
    · exact G.colored _ _ _ e.2
    · exact F.colored _ _ (.inl (p,a)) e
  upper := by
    intro J ok w small cap zero
    obtain ⟨I,U,rfl⟩ := Gather.split J
    have old : Safe F.graph I := fun z hz y hy =>
      ok (.inr z) (mem_right.mpr hz) (.inr y) (mem_right.mpr hy)
    have each (q : Q) : Safe G.graph (U q) := fun x hx y hy e =>
      ok (.inl (q,x)) (mem_left.mpr hx) (.inl (q,y)) (mem_left.mpr hy) ⟨rfl,e⟩
    let W (q : Q) := Sum.elim (fun pa : P×A => w (q,pa.1) pa.2)
      (fun x : X => if x ∈ U q then 1 else 0)
    have evalW (q : Q) : ∑ b, W q b = (U q).card + ∑ p, ∑ a, w (q,p) a := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp [W,add_comm]
    have bounded : ∀ q b, W q b ≤ 4 := by
      rintro q (⟨p,a⟩|x)
      · exact small (q,p) a
      · change (if x ∈ U q then 1 else 0) ≤ 4
        split <;> decide
    have paid : ∀ q, ∑ b, W q b ≤ t := by
      intro q
      rw [evalW]
      exact G.upper (U q) (each q) (fun p => w (q,p))
        (fun p => small (q,p)) (fun p => cap (q,p))
        (fun x hx p a e => zero (.inl (q,x)) (mem_left.mpr hx) (q,p) a ⟨rfl,e⟩)
    have allowed : ∀ z ∈ I, ∀ q b, F.touch z q b → W q b = 0 := by
      rintro z hz q (⟨p,a⟩|x) e
      · exact zero (.inr z) (mem_right.mpr hz) (q,p) a e
      · exact if_neg fun hx =>
          ok (.inr z) (mem_right.mpr hz) (.inl (q,x)) (mem_left.mpr hx) e
    have ans := F.upper I old W bounded paid allowed
    simp only [evalW,sum_add_distrib] at ans
    rw [Gather.count,Fintype.sum_prod_type,add_assoc]
    exact ans

/-- The extra forbiddances supplied by the host are avoided on the
entire retained inner slots. Consequently the inner contact tolerance
is unchanged, even though old incidences are all kept. -/
theorem openSlots_success (F : Frame ((P×A)⊕X) Y Q Z (Sum.elim (col ∘ Prod.snd) ty) tag t (2*M) k)
    (G : Frame A Y P X col ty s L t) [Fintype Z] (E : Finset ((Q×P)⊕((Q×X)⊕Z)))
    (bad : Finset (P⊕X) → Prop)
    (below : ∀ q, ¬bad (inside E q) → G.reserves (inside E q) M)
    (ok : F.success (above E bad)) : (F.openSlots G).success E := by
  obtain ⟨I,U,J⟩ := ok
  have choose (q : Q) : ∃ (D : Finset X) (V : Finset P),
      (q ∈ U → G.Ready (inside E q) D V) ∧ (q ∉ U → D = ∅ ∧ V = ∅) ∧
      (∀ x ∈ D, ∀ z ∈ I, ¬F.touch z q (.inr x)) ∧
      (∀ p ∈ V, ∀ z ∈ I, ∀ a, ¬F.touch z q (.inl (p,a))) := by
    by_cases h : q ∈ U
    · obtain ⟨R,size,cover⟩ := J.width q h
      obtain ⟨D,V,d,ox,op⟩ := below q (fun e => J.exists_slot q h (above_left.mpr e))
        R size
      exact ⟨D,V,fun _ => d,fun e => (e h).elim,fun x hx z hz a => ox x hx (cover z hz _ a),
        fun p hp z hz a e => op p hp a (cover z hz _ e)⟩
    · exact ⟨∅,∅,by simp [h]⟩
  choose D V inner empty ox op using choose
  have dmem {x q} (h : x ∈ D q) : q ∈ U := by
    by_contra n
    rw [(empty q n).1] at h
    exact notMem_empty _ h
  have vmem {p q} (h : p ∈ V q) : q ∈ U := by
    by_contra n
    rw [(empty q n).2] at h
    exact notMem_empty _ h
  refine ⟨merge I D,pack V,?_,?_,?_,?_,?_⟩
  · rintro (⟨q,x⟩|z) hx (⟨r,y⟩|w) hy e
    · obtain ⟨rfl,adj⟩ := e
      exact (inner q (dmem (mem_left.mp hx))).safe _ (mem_left.mp hx) _ (mem_left.mp hy) adj
    · exact ox _ _ (mem_left.mp hx) _ (mem_right.mp hy) e
    · exact ox _ _ (mem_left.mp hy) _ (mem_right.mp hx) e
    · exact J.safe _ (mem_right.mp hx) _ (mem_right.mp hy) e
  · have item (q : Q) : (D q).card + (V q).card*s = if q ∈ U then t else 0 := by
      by_cases h : q ∈ U
      · rw [if_pos h]
        exact (inner q h).size
      · simp [(empty q h).1,(empty q h).2,h]
    rw [Gather.count,pack_count,add_assoc,sum_mul,← sum_add_distrib]
    simpa [item] using J.size
  · rintro (⟨q,x⟩|z) hx h
    · exact (inner q (dmem (mem_left.mp hx))).clean x (mem_left.mp hx)
        (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact J.clean z (mem_right.mp hx) (above_right.mpr h)
  · rintro ⟨q,p⟩ hp h
    exact (inner q (vmem (pack_mem.mp hp))).exists_slot p (pack_mem.mp hp)
      (mem_filter.mpr ⟨mem_univ _,h⟩)
  · rintro ⟨q,p⟩ hp
    obtain ⟨D',few,cover⟩ := (inner q (vmem (pack_mem.mp hp))).width p (pack_mem.mp hp)
    refine ⟨D',few,?_⟩
    rintro (⟨r,x⟩|z) hx a e
    · obtain ⟨rfl,adj⟩ := e
      exact cover x (mem_left.mp hx) a adj
    · exact (op q p (pack_mem.mp hp) z (mem_right.mp hx) a e).elim

end
end Slots.Frame
