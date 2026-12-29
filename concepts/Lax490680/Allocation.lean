import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union

/-!
---
title: Covering requested columns after row deletions
type: lemma
---
Each entry of a table marks a set of pieces. After any $k$ rows are lost
we may request up to $k$ columns. Every piece in each requested column
can be assigned a distinct surviving row marking that piece. The chosen
rows together mark at most $500m^2$ pieces in any unrequested column.
Here $m$ bounds the binary length of the column index.
-/

namespace Lax490680.Allocation
open Finset

variable {R N P : Type}

def touched [DecidableEq P] (M : R → N → Finset P) (U : Finset R) (x : N) :=
  U.biUnion fun r => M r x

def Serves (M : R → N → Finset P) (X : Finset N) (U : Finset R) : Prop :=
  ∃ row : N → P → R, (∀ x ∈ X, ∀ b, row x b ∈ U ∧ b ∈ M (row x b) x) ∧
    ∀ x ∈ X, ∀ b, ∀ y ∈ X, ∀ c, row x b = row y c → x = y ∧ b = c

axiom allocate (R N P : Type) [Fintype R] [Fintype N] [Fintype P]
    [DecidableEq R] [DecidableEq N] [DecidableEq P]
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (cap : k < 2 ^ m)
    (names : Fintype.card N ≤ 2 ^ m) (wide : 32 ≤ Fintype.card P)
    (room : 2*m*k*(Fintype.card P)^4*(1000*m) ≤ Fintype.card R) :
    ∃ M : R → N → Finset P, ∀ L : Finset R, L.card ≤ k → ∀ X : Finset N, X.card ≤ k →
      ∃ U ⊆ univ \ L, Serves M X U ∧ ∀ x ∉ X, (touched M U x).card ≤ m * (500*m)

end Lax490680.Allocation
