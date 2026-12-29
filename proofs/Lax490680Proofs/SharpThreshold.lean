import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

import Lax490680.Construction
import Lax490680.Padding
import Lax490680.Dyadic
import Lax490680.Prescribed
import Lax490680.Density
import Lax490680.Endpoint
import Lax490680.Threshold
import Lax490680.Conjecture

namespace Lax490680Proofs

open Lax490680.Transversal
namespace Conclusions

/--
---
conclusion: Lax490680.Dyadic.dyadic
assumptions:
  - Lax490680.Construction.construct
  - Lax490680.Padding.pad
---
Construct the graph for $k$ first. The density bound permits padding to
$N$ vertices. The factor two lost in padding was reserved in the choice
of the rate.
-/
theorem dyadic :
    ∃ A F : ℕ, ∀ j : ℕ, ∀ c : ℝ, 0 < c → c + (1/2)^j ≤ 1/2 →
      ∀ N k : ℕ, 1 ≤ k → (k : ℝ) ≤ c*N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ G.indepNum = k ∧
        ∀ P, HitsMax G P → N ≤ 2^((A+j)^F) * P.card := by
  obtain ⟨A,F,build⟩ := Lax490680.Construction.construct
  refine ⟨A,F,?_⟩
  intro j c hc margin N k hk room
  obtain ⟨β,pos,lower,h⟩ := build j c hc margin
  obtain ⟨V,f,G,n,t,p⟩ := Lax490680.Padding.pad (h k hk) hc pos.le hk room
  refine ⟨V,f,G,n,t,?_⟩
  intro P hit
  have le := (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg N)).trans (p P hit)
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm] at le
  exact_mod_cast le

/--
---
conclusion: Lax490680.Prescribed.prescribed
assumptions:
  - Lax490680.Dyadic.dyadic
---
Choose a dyadic number smaller than the fixed gap $1/2-c$.
The reciprocal of the resulting integer factor is independent of both
$N$ and $k$.
-/
theorem prescribed :
    ∀ c : ℝ, 0 < c → c < 1/2 → ∃ b : ℝ, 0 < b ∧
      ∀ N k : ℕ, 1 ≤ k → (k : ℝ) ≤ c*N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ G.indepNum = k ∧ ∀ P, HitsMax G P → b*N ≤ P.card := by
  intro c hc below
  obtain ⟨A,F,supply⟩ := Lax490680.Dyadic.dyadic
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr below) (show (1:ℝ)/2 < 1 by norm_num)
  let a := (A+j)^F
  refine ⟨1/(2:ℝ)^a,by positivity,?_⟩
  intro N k hk room
  obtain ⟨V,f,G,n,t,p⟩ := supply j c hc (by linarith) N k hk room
  refine ⟨V,f,G,n,t,?_⟩
  intro P hit
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast p P hit

/--
---
conclusion: Lax490680.Density.at_density
assumptions:
  - Lax490680.Prescribed.prescribed
---
Choose a density strictly between $c$ and $1/2$. For all sufficiently
large orders the least integer strictly above $cN$ is an admissible
target at this higher density.
-/
theorem at_density {c : ℝ} (pos : 0 < c) (small : c < 1 / 2) :
    ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ c*N < G.indepNum ∧ (G.indepNum : ℝ) ≤ c*N+1 ∧
        ∀ P, HitsMax G P → b*N ≤ P.card := by
  classical
  let d := (c+1/2)/2
  obtain ⟨b,hb,build⟩ := Lax490680.Prescribed.prescribed d (by unfold d; linarith) (by unfold d; linarith)
  have diff : 0 < d-c := by unfold d; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(d-c))
  refine ⟨b,hb,n,?_⟩
  intro N hN
  have large := (div_lt_iff₀ diff).mp (hn.trans_le (Nat.cast_le.mpr hN))
  have witness := exists_nat_gt (c*N)
  let k := Nat.find witness
  have lower : c*N < k := Nat.find_spec witness
  have kp : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega, Nat.cast_zero] at lower
    exact (not_lt.mpr (mul_nonneg pos.le (Nat.cast_nonneg N))) lower
  have upper : (k : ℝ) ≤ c*N+1 := by
    have le : (((k-1 : ℕ) : ℝ)) ≤ c*N := not_lt.mp
      (Nat.find_min witness (show k-1 < k by omega))
    rw [Nat.cast_sub kp,Nat.cast_one] at le
    linarith
  obtain ⟨V,f,G,order,size,hit⟩ := build N k kp (by nlinarith only [upper,large])
  exact ⟨V,f,G,order,by rw [size]; exact lower,by rw [size]; exact upper,hit⟩

/--
---
conclusion: Lax490680.Threshold.threshold
assumptions:
  - Lax490680.Endpoint.endpoint
  - Lax490680.Density.at_density
---
The density construction gives one direction. For $c\ge 1/2$ a
transversal of size at most two contradicts any fixed positive linear
lower bound at large orders.
-/
theorem threshold {c : ℝ} (pos : 0 < c) :
    (∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ c*N ≤ G.indepNum ∧
        ∀ P, HitsMax G P → b*N ≤ P.card) ↔ c < 1 / 2 := by
  classical
  constructor
  · rintro ⟨b,hb,n,h⟩
    by_contra! big
    obtain ⟨m,hm⟩ := exists_nat_gt (2/b)
    let N := n+m+1
    have large := (div_lt_iff₀ hb).mp
      (hm.trans_le (Nat.cast_le.mpr (show m ≤ N by unfold N; omega)))
    obtain ⟨V,f,G,order,dense,hit⟩ := h N (by unfold N; omega)
    let _ : Nonempty V := Fintype.card_pos_iff.mp (by rw [order]; unfold N; omega)
    obtain ⟨P,cover,size⟩ := Lax490680.Endpoint.endpoint G
    have half : N ≤ 2*G.indepNum := by
      have z : (N : ℝ) ≤ 2*(G.indepNum : ℝ) :=
        by nlinarith only [dense,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg N)]
      exact_mod_cast z
    have few : (P.card : ℝ) ≤ 2 := by exact_mod_cast (show P.card ≤ 2 by omega)
    nlinarith only [hit P cover,large,few]
  · intro small
    obtain ⟨b,hb,n,h⟩ := Lax490680.Density.at_density pos small
    refine ⟨b,hb,n,?_⟩
    intro N hN
    obtain ⟨V,f,G,order,lower,_,hit⟩ := h N hN
    exact ⟨V,f,G,order,lower.le,hit⟩

/--
---
conclusion: Lax490680.Conjecture.counterexample
assumptions:
  - Lax490680.Density.at_density
---
Use the complement of the graph at density $c$. Maximum cliques there
are exactly the original maximum independent sets. Taking $\varepsilon$
to be half the guaranteed transversal ratio gives a contradiction.
-/
theorem counterexample {c : ℝ} (pos : 0 < c) (small : c < 1 / 2) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = N →
          c*N ≤ G.cliqueNum →
          ∃ P : Finset V, (P.card : ℝ) ≤ ε*N ∧
            ∀ K : Finset V, G.IsClique (↑K : Set V) → K.card = G.cliqueNum → ¬ Disjoint K P) := by
  intro sublinear
  obtain ⟨b,hb,n,graphs⟩ := Lax490680.Density.at_density pos small
  obtain ⟨m,all⟩ := sublinear (b/2) (by positivity)
  let N := n+m+1
  obtain ⟨V,f,G,size,lower,_,hits⟩ := graphs N (by unfold N; omega)
  obtain ⟨P,few,cover⟩ := all N (by unfold N; omega) V Gᶜ size (by simpa using lower.le)
  have big := hits P (fun K ind card => cover K (by simpa using ind) (by simpa using card))
  have posN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by unfold N; omega)
  linarith [mul_pos hb posN]

end Conclusions
