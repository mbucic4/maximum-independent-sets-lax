/-
Finite record format for both directions of the block construction.
A row chooses one job. All indices and relations are fixed before
reading the word, including the groups and the row of each sender.
-/
import Lax490680Proofs.TestInterface

namespace Lax490680Proofs

open Finset
namespace ShortClauses

/-- S schedules, C units, H rows, J parts to cover and U available jobs. -/
structure RecordData (S C H J U : Type) where
  group : Finset C
  high : ℕ
  low : ℕ
  ownRow : C → Option H
  ok : H → U → Prop
  touches : H → U → J → Prop
  owner : S → C → J → Prop
  on : H → U → Prop

variable {S C H J U : Type} [DecidableEq C]

/-- Every valid schedule, quota and cover choice may be used. -/
structure Record (P : RecordData S C H J U) where
  schedule : S
  kept : Finset C
  job : H → U
  upper : (P.group ∩ kept).card = P.high
  lower : (kept \ P.group).card = P.low
  valid : ∀ h, P.ok h (job h)
  cover : ∀ j, (∃ c ∈ kept, P.owner schedule c j) ∨ ∃ h, P.touches h (job h) j
  intact : ∀ h, P.on h (job h) → ∀ c, P.ownRow c = some h → c ∈ kept

/-- All senders in an activated row report the same status. -/
def Record.active {P : RecordData S C H J U} (w : Record P) (c : C) : Prop :=
  ∃ h, P.ownRow c = some h ∧ P.on h (w.job h)

end ShortClauses
