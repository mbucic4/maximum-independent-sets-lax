import Lax490680Proofs.CapUpper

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

variable [Fintype C] [Fintype Z]
structure Machine (F : Board P col ty r x) (B : Type) where
  clauses : C → D → Clause B
  honest : ∀ w, ∃ m : B → Bool, ∀ c, ¬P.active w c → ∀ d, Holds m (clauses c d)
  upper : ∀ J u, Valid F clauses J u → J.card + ∑ p, ∑ a, u p a ≤ t
  bal : Balanced col

theorem installMachine [Nonempty A] (F : Board P col ty r x)
    (test : Check C W P.active gap lim)
    (budget : Budget (Fintype.card D) (Fintype.card A) x gap lim price)
    (bal : Balanced col) : Nonempty (Machine F test.B) := by
  let _ := test.fiI
  have room (c : C) : 2*gap*(support (test.μ c)).card < Fintype.card D :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ ((card_le_univ _).trans test.count)) budget.support
  obtain ⟨q,n,f,pass,reject⟩ :=
    Lax490680.Sampling.install (D := D) test.μ test.q test.mass test.pos
      (fun m => P.active (test.record m)) gap budget.pos room test.reject
  refine ⟨⟨q,?_,?_,bal⟩⟩
  · intro w
    obtain ⟨m,hm⟩ := test.honest w
    exact ⟨m,fun c h => pass m c (hm _ h)⟩
  · intro J u valid
    apply valid.upper budget (test.record (decode col q J))
    intro c act
    obtain ⟨bad,nb,hb⟩ := reject _ _ act
    exact ⟨bad,f.trans_le (Nat.mul_le_mul_left _ nb),hb⟩

def Machine.frame (T : Machine F B) (N : ℕ) :
    Frame A Y (Latent V D) (Output V D A Z) col (shade V D col ty) r N t where
  graph := F.build T.clauses
  touch := F.contact
  proper _ _ h := h.1
  colored _ _ _ h := h.1
  upper J safe u one score clean :=
    T.upper J u ⟨safe,T.bal,one,score,clean⟩

end Board

end
end Slots
