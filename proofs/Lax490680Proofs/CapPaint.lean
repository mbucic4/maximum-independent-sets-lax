import Lax490680Proofs.CapGraph
import Lax490680Proofs.VolGather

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

open Gather

structure Paint (P : Plan C W D A Z V s t L price) (q : C → D → Clause B)
    (w : W) where
  l : C → D → Label
  m : B → Bool
  star : ∀ c d, l c d = none → P.active w c
  read : ∀ c d j, l c d = some j → m (q c d j).1 = (q c d j).2

variable {w : W} [Fintype C] {N : ℕ}

structure Input (F : Board P col ty r x) (N : ℕ) (w : W) (I : Finset Z) (S : C → Finset D) : Prop where
  safe : Safe F.graph I
  size : I.card + ∑ c, ∑ d ∈ S c, F.value c d = t
  marks : ∀ z ∈ I, ∀ c, P.active w c → ¬P.marks c (.inr z)
  width : ∀ c d, d ∈ S c → ∃ M : Finset A, M.card ≤ N ∧
    (∀ z ∈ I, ∀ a, F.touch z c d a → a ∈ M) ∧
    (∀ i, P.active w i → ∀ a, P.marks i (.inl (c,d,a)) → a ∈ M)

variable {S : C → Finset D} {I : Finset Z} {R : Paint P q w}

def painted (R : Paint P q w) (I : Finset Z) (H : {c // V c} → D → Finset A) :
    Finset (Output V D A Z) :=
  Gather.merge I (fun i => Gather.pack fun d => (H i d).image (fun a => (a,R.l i.val d)))

variable {H : {c // V c} → D → Finset A}

omit [Fintype A] in
@[simp] theorem painted_left {i : {c // V c}} {d : D} {a : A} {l : Label} :
    Sum.inl (i,d,a,l) ∈ painted R I H ↔ a ∈ H i d ∧ R.l i.val d = l := by simp [painted]

omit [Fintype A] in
@[simp] theorem painted_right {z : Z} : Sum.inr z ∈ painted R I H ↔ z ∈ I := by
  simp [painted]

structure Fill (F : Board P col ty r x) (w : W) (I : Finset Z) (S : C → Finset D)
    (H : {c // V c} → D → Finset A) : Prop where
  size : ∀ i d, (H i d).card = if d ∈ S i.val then F.value i.val d else 0
  safe : ∀ i d, Safe (F.body i.val d) (H i d)
  avoid : ∀ i d a, a ∈ H i d → ∀ z ∈ I, ¬F.touch z i.val d a
  mask : ∀ i d a, a ∈ H i d → ∀ c, P.active w c → ¬P.marks c (.inl (i.val,d,a))

omit [Fintype A] in
theorem Paint.claim (R : Paint P q w) {v : Output V D A Z}
    (hv : v ∈ painted R I H) {b : B} {u : Bool} (say : assertsBit q v b u) :
    R.m b = u := by
  obtain ⟨i,d,a,j,rfl,hj⟩ := say
  have eq := R.read i.val d j (painted_left.mp hv).2
  rw [hj] at eq
  exact eq

omit [Fintype A] in
theorem Paint.send (R : Paint P q w) {v : Output V D A Z}
    (hv : v ∈ painted R I H) {i : C} (send : sends v i) : P.active w i := by
  obtain ⟨c,d,a,rfl,rfl⟩ := send
  exact R.star _ _ (painted_left.mp hv).2

theorem Input.safePaint (T : Input F N w I S) (R : Paint P q w)
    (J : Fill F w I S H) : Safe (F.build q) (painted R I H) := by
  have clean : ∀ a ∈ painted R I H, ∀ b ∈ painted R I H, ¬F.arrow q a b := by
    intro a ha b hb edge
    rcases edge with edge|⟨j,hj,hk⟩|⟨i,hi,mark⟩
    · rcases a with ⟨i,d,x,l⟩|z <;> rcases b with ⟨j,e,y,m⟩|v
      · obtain ⟨rfl,rfl,adj⟩ := edge
        obtain ⟨hx,hl⟩ := painted_left.mp ha
        obtain ⟨hy,hm⟩ := painted_left.mp hb
        exact adj.elim (fun h => J.safe _ _ _ hx _ hy h.1)
          (fun ne => ne (hl.symm.trans hm))
      · exact edge
      · exact J.avoid _ _ _ (painted_left.mp hb).1 _ (painted_right.mp ha) edge
      · exact T.safe _ (painted_right.mp ha) _ (painted_right.mp hb) edge
    · have eq := (R.claim ha hj).symm.trans (R.claim hb hk)
      contradiction
    · have act := R.send ha hi
      rcases b with ⟨c,d,a,l⟩|y
      · exact J.mask _ _ _ (painted_left.mp hb).1 i act mark
      · exact T.marks y (painted_right.mp hb) _ act mark
  exact fun a ha b hb e => e.2.elim (clean a ha b hb) (clean b hb a ha)

theorem Input.widthPaint (T : Input F N w I S) (R : Paint P q w)
    (i : {c // ¬V c}) (d : D) (hd : d ∈ S i.val) :
    ∃ M : Finset A, M.card ≤ N ∧ ∀ z ∈ painted R I H, ∀ a, F.contact z (i,d) a → a ∈ M := by
  obtain ⟨M,small,touch,mask⟩ := T.width i.val d hd
  refine ⟨M,small,?_⟩
  intro z hz a e
  rcases e.2 with ⟨y,rfl,hy⟩|⟨c,hc,mark⟩
  · exact touch _ (painted_right.mp hz) a hy
  exact mask c (R.send hz hc) a mark

theorem Input.sizePaint (T : Input F N w I S) (R : Paint P q w)
    (J : Fill F w I S H) :
    (painted R I H).card + (Gather.pack (fun i : {c // ¬V c} => S i.val)).card * r = t := by
  let f (c : C) := ∑ d ∈ S c, F.value c d
  have yes (i : {c // V c}) :
      (Gather.pack (fun d => (H i d).image (fun a => (a,R.l i.val d)))).card = f i.val := by
    rw [Gather.pack_count]
    have eq (d : D) : ((H i d).image (fun a => (a,R.l i.val d))).card =
        (H i d).card := card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
    simp only [eq,J.size]
    unfold f
    rw [← sum_filter (fun d => d ∈ S i.val)]
    have he : univ.filter (fun d => d ∈ S i.val) = S i.val := by ext; simp
    rw [he]
  have no (i : {c // ¬V c}) : (S i.val).card * r = f i.val := by
    simp [f,F.plain _ i.property]
  have sz : I.card + ∑ c, f c = t := T.size
  rw [← Fintype.sum_subtype_add_sum_subtype V] at sz
  rw [painted,Gather.count,Gather.pack_count,sum_mul]
  simp only [yes,no,add_assoc]
  exact sz
end Board

end
end Slots
