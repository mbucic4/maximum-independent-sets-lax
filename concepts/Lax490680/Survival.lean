import Lax490680.Transversal
import Lax490680.Uniform

/-!
---
title: From random erasures to arbitrary forbidden sets
type: lemma
---
Group vertices into blocks. A random set of blocks is erased. Outside
an event of probability at most $2^{-e}$ an independent set of the
target size $k$ survives, and no independent set exceeds $k$.
Assume every fixed set of $t<h$ blocks is erased together with
probability at least $2^{-rt}$. If $rh\le e$ and $r,h>0$, then
$\alpha(G)=k$ and $h(G)\ge h$.
-/

namespace Lax490680.Survival
open Lax490680.Transversal Lax490680.Uniform

axiom survive {V Ω A : Type} [Fintype V] [Fintype Ω] [DecidableEq A]
    {G : SimpleGraph V} {k e r : ℕ} {h : ℝ} (block : V → A)
    (erased : Ω → Finset A) (bad : Ω → Prop)
    (rare : chance bad ≤ risk e)
    (cover : ∀ W : Finset A, (W.card : ℝ) < h →
      risk r ^ W.card ≤ chance (fun x => W ⊆ erased x))
    (score : r * h ≤ e) (hr : 0 < r) (hh : 0 < h)
    (lift : ∀ x, ¬bad x → ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ I.card = k ∧
      ∀ v ∈ I, block v ∉ erased x)
    (cap : G.indepNum ≤ k) :
    G.indepNum = k ∧ ∀ P, HitsMax G P → h ≤ P.card

end Lax490680.Survival
