/-
Greedy choice of the sets used for forcing bins. Use words of
length L = K r on an alphabet of size 2^(2K) and take their graphs.
No asymptotics or probability estimates are needed for existence.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace Lax490680Proofs

open Finset
namespace MaximumTransversals.BinSets

abbrev Word (L B : ℕ) := Fin L → Fin B
variable {L B : ℕ}
def eqs (u v : Word L B) : Finset (Fin L) := univ.filter (fun i => u i = v i)
def close (u : Word L B) (r : ℕ) : Finset (Word L B) :=
  univ.filter (fun v => r ≤ (eqs u v).card)
def equalOn (u : Word L B) (A : Finset (Fin L)) : Finset (Word L B) :=
  univ.filter (fun v => ∀ i ∈ A, u i = v i)

lemma fixed_card (u : Word L B) (A : Finset (Fin L)) :
    (equalOn u A).card ≤ B^(L - A.card) := by
  let f (v : Word L B) : (↑(Aᶜ : Finset (Fin L)) → Fin B) := fun i => v i.val
  have inj : Set.InjOn f (↑(equalOn u A)) := by
    intro v hv w hw he
    funext i
    by_cases h : i ∈ A
    · exact ((mem_filter.mp hv).2 i h).symm.trans ((mem_filter.mp hw).2 i h)
    · exact congrFun he ⟨i,mem_compl.mpr h⟩
  have h := card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) inj
  simpa [Fintype.card_fun,card_compl] using h

def graph (u : Word L B) : Finset (Fin L × Fin B) :=
  univ.image (fun i => (i,u i))

theorem graph_small (u v : Word L B) :
    (graph u ∩ graph v).card ≤ (eqs u v).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hu,hv⟩ := mem_inter.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,he⟩ := mem_image.mp hv
    have := congrArg Prod.fst he
    change j = i at this
    subst j
    exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd he.symm⟩
  · intro p hp q hq he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hp).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp hq).1
    change i = j at he
    rw [he]

end MaximumTransversals.BinSets
