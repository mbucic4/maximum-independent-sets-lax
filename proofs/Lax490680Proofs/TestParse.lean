/-
One-hot witnesses for the common word. A single word specifies one
schedule, one job per row and one distinct retained unit per seat.
Read and write are proved independently of all circuit bounds.
-/
import Lax490680Proofs.TestSeats

namespace Lax490680Proofs

open Finset
open scoped Classical
namespace ShortClauses.RecordData
variable {S C H J U : Type} (P : RecordData S C H J U)

abbrev Key := S ⊕ (H × U) ⊕ (P.Seat × C)

def Single {I : Type} (a : I → Prop) : Prop :=
  (∃ i, a i) ∧ ∀ i j, a i → a j → i = j

theorem single_iff {I : Type} {a : I → Prop} :
    Single a ↔ ∃ z, ∀ i, a i ↔ z = i := by
  constructor
  · rintro ⟨⟨z,hz⟩,h⟩
    exact ⟨z,fun i => ⟨h z i hz, fun e => e ▸ hz⟩⟩
  · rintro ⟨z,hz⟩
    exact ⟨⟨z,(hz z).mpr rfl⟩, fun i j hi hj => ((hz i).mp hi).symm.trans ((hz j).mp hj)⟩

def sched (m : P.Key → Bool) (s : S) := m (.inl s) = true
def job (m : P.Key → Bool) (h : H) (u : U) := m (.inr (.inl (h,u))) = true
def sits (m : P.Key → Bool) (i : P.Seat) (c : C) := m (.inr (.inr (i,c))) = true

def chosen (m : P.Key → Bool) (c : C) := ∃ i, P.sits m i c

def marks (m : P.Key → Bool) (c : C) : Prop :=
  ∃ h u, P.job m h u ∧ (P.ownRow c = some h ∧ P.on h u)

def legal (m : P.Key → Bool) : Prop :=
  ((Single (P.sched m) ∧ ∀ h, Single (P.job m h)) ∧
   ((∀ i, Single (P.sits m i)) ∧ ∀ i j c, P.sits m i c → P.sits m j c → i = j)) ∧
  (((∀ i c, P.sits m i c → (c ∈ P.group ↔ P.upperSeat i)) ∧
    (∀ h u, P.job m h u → P.ok h u)) ∧
   ((∀ j, (∃ s c, P.sched m s ∧ (P.chosen m c ∧ P.owner s c j)) ∨
          ∃ h u, P.job m h u ∧ P.touches h u j) ∧
    (∀ h u c, (P.job m h u ∧ (P.on h u ∧ P.ownRow c = some h)) → P.chosen m c)))

def accepts (c : C) (m : P.Key → Bool) := P.legal m ∧ ¬ P.marks m c

variable [DecidableEq C]

/-- Every legal word has one record with precisely the marked senders. -/
theorem read [Fintype C] (m : P.Key → Bool) (valid : P.legal m) :
    ∃ w : Record P, ∀ c, w.active c ↔ P.marks m c := by
  obtain ⟨⟨⟨sch,jobs⟩,⟨seats,inj⟩⟩,⟨⟨tag,ok⟩,⟨cover,intact⟩⟩⟩ := valid
  obtain ⟨s,hs⟩ := single_iff.mp sch
  choose j hj using fun h => single_iff.mp (jobs h)
  choose f hf using fun i => single_iff.mp (seats i)
  let K := univ.filter (P.chosen m)
  have det (c : C) : c ∈ K ↔ P.chosen m c := by simp [K]
  have fit : P.fits f := by
    constructor
    · intro i i' h
      exact inj i i' (f i) ((hf _ _).mpr rfl) ((hf _ _).mpr h.symm)
    · exact fun i => tag i (f i) ((hf _ _).mpr rfl)
  have count := (P.seats K).mpr ⟨f, fit, fun c =>
    (det c).trans (exists_congr fun i => hf i c)⟩
  refine ⟨{
    schedule := s
    kept := K
    job := j
    upper := count.1
    lower := count.2
    valid := fun h => ok h (j h) ((hj _ _).mpr rfl)
    cover := ?_
    intact := fun h on c row => (det c).mpr
      (intact h (j h) c ⟨(hj _ _).mpr rfl,on,row⟩)
  }, ?_⟩
  · intro l
    rcases cover l with ⟨s',c,hs',hc,ho⟩ | ⟨h,u,hu,ht⟩
    · rw [← (hs s').mp hs'] at ho
      exact Or.inl ⟨c,(det c).mpr hc,ho⟩
    · rw [← (hj h u).mp hu] at ht
      exact Or.inr ⟨h,ht⟩
  · intro c
    constructor
    · rintro ⟨h,row,on⟩
      exact ⟨h,j h,(hj _ _).mpr rfl,row,on⟩
    · rintro ⟨h,u,hu,row,on⟩
      rw [← (hj h u).mp hu] at on
      exact ⟨h,row,on⟩

/-- Write a valid record with all its inactive predicates simultaneously true. -/
theorem write (w : Record P) :
    ∃ m : P.Key → Bool, ∀ c, ¬w.active c → P.accepts c m := by
  obtain ⟨f,⟨inj,tag⟩,image⟩ := (P.seats w.kept).mp ⟨w.upper,w.lower⟩
  let m : P.Key → Bool := Sum.elim (fun s => decide (w.schedule = s))
    (Sum.elim (fun p => decide (w.job p.1 = p.2)) (fun p => decide (f p.1 = p.2)))
  have hs (s : S) : P.sched m s ↔ w.schedule = s := decide_eq_true_iff
  have hj (h : H) (u : U) : P.job m h u ↔ w.job h = u := decide_eq_true_iff
  have hf (i : P.Seat) (c : C) : P.sits m i c ↔ f i = c := decide_eq_true_iff
  have keep (c : C) : P.chosen m c ↔ c ∈ w.kept :=
    (exists_congr fun i => hf i c).trans (image c).symm
  have valid : P.legal m := by
    refine ⟨⟨⟨single_iff.mpr ⟨_,hs⟩, fun h => single_iff.mpr ⟨_,hj h⟩⟩,
      ⟨fun i => single_iff.mpr ⟨_,hf i⟩,?_⟩⟩, ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
    · exact fun i j c hi hj' => inj (((hf i c).mp hi).trans ((hf j c).mp hj').symm)
    · intro i c h
      rw [← (hf i c).mp h]
      exact tag i
    · intro h u hu
      rw [← (hj h u).mp hu]
      exact w.valid h
    · intro l
      rcases w.cover l with ⟨c,hc,ho⟩ | ⟨h,ht⟩
      · exact Or.inl ⟨_,c,(hs _).mpr rfl,(keep c).mpr hc,ho⟩
      · exact Or.inr ⟨h,_,(hj _ _).mpr rfl,ht⟩
    · rintro h u c ⟨hu,on,row⟩
      rw [← (hj h u).mp hu] at on
      exact (keep c).mpr (w.intact h on c row)
  refine ⟨m,fun c off => ⟨valid,?_⟩⟩
  rintro ⟨h,u,hu,row,on⟩
  rw [← (hj h u).mp hu] at on
  exact off ⟨h,row,on⟩

/-- Illegal words are rejected by every sender, so any valid fallback works. -/
theorem recover [Fintype C] (hne : Nonempty (Record P)) (m : P.Key → Bool) :
    ∃ w : Record P, ∀ c, w.active c → ¬P.accepts c m := by
  by_cases h : P.legal m
  · obtain ⟨w, hw⟩ := P.read m h
    exact ⟨w, fun c a b => b.2 ((hw c).mp a)⟩
  · exact hne.elim fun w => ⟨w, fun _ _ b => h b.1⟩

end ShortClauses.RecordData
