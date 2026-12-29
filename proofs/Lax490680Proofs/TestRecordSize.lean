/-
Compile the actual schedule, quota, row and cover predicate. Each bound
is per sender and includes every part of the validity check.
-/
import Lax490680Proofs.TestFormula
import Lax490680Proofs.TestParse

namespace Lax490680Proofs

namespace ShortClauses.RecordData
open Formula

variable {S C H J U : Type} [Fintype S] [Fintype C] [Fintype H] [Fintype J] [Fintype U]
  [DecidableEq C] (P : RecordData S C H J U) {n : ℕ}

private theorem oneHot {A I : Type} [Fintype I] {d : ℕ} (hn : 2 ≤ n)
    (hi : Fintype.card I ≤ n) (v : I → A) :
    Small n (d+4) (fun m => Single (fun i => m (v i) = true)) := by
  unfold Single
  apply pair hn And
  · apply Formula.any hn hi
    exact fun i => atom hn (v i)
  · apply Formula.all hn hi
    intro i
    apply Formula.all hn hi
    intro j
    exact pair hn (fun a b => a → b → i = j) (atom hn (v i)) (atom hn (v j))

theorem predicate (hne : Nonempty (Record P)) (hn : 2 ≤ n)
    (s : Fintype.card S ≤ n) (c : Fintype.card C ≤ n) (h : Fintype.card H ≤ n)
    (j : Fintype.card J ≤ n) (u : Fintype.card U ≤ n) (z : C) :
    Small n 11 (P.accepts z) := by
  have t := (P.seats_le hne).trans c
  unfold accepts legal marks
  apply pair hn (fun a b => a ∧ ¬b)
  · apply pair hn And
    · apply pair hn And
      · apply pair hn And
        · exact oneHot (d := 3) hn s Sum.inl
        · apply Formula.all hn h
          intro r
          exact oneHot (A := P.Key) (d := 2) hn u (fun x => .inr (.inl (r,x)))
      · apply pair hn And
        · apply Formula.all hn t
          intro i
          exact oneHot (A := P.Key) (d := 2) hn c (fun x => .inr (.inr (i,x)))
        · apply Formula.all hn t
          intro i
          apply Formula.all hn t
          intro i'
          apply Formula.all hn c
          intro x
          exact pair hn (fun a b => a → b → i = i') (atom (A := P.Key) hn (.inr (.inr (i,x))))
            (atom (A := P.Key) hn (.inr (.inr (i',x))))
    · apply pair hn And
      · apply pair hn And
        · apply Formula.all hn t
          intro i
          apply Formula.all hn c
          intro x
          exact pair hn (fun a b => a → b) (atom (A := P.Key) hn (.inr (.inr (i,x))))
            (fixed hn (x ∈ P.group ↔ P.upperSeat i))
        · apply Formula.all hn h
          intro r
          apply Formula.all hn u
          intro x
          exact pair hn (fun a b => a → b) (atom (A := P.Key) hn (.inr (.inl (r,x)))) (fixed hn (P.ok r x))
      · apply pair hn And
        · apply Formula.all hn j
          intro l
          apply pair hn Or
          · apply Formula.any hn s
            intro a
            apply Formula.any hn c
            intro x
            apply pair hn And
            · exact atom (A := P.Key) hn (.inl a)
            · apply pair hn And
              · unfold chosen
                apply Formula.any hn t
                exact fun i => atom (A := P.Key) hn (.inr (.inr (i,x)))
              · exact fixed hn (P.owner a x l)
          · apply Formula.any hn h
            intro r
            apply Formula.any hn u
            intro x
            exact pair hn And (atom (A := P.Key) hn (.inr (.inl (r,x)))) (fixed hn (P.touches r x l))
        · apply Formula.all hn h
          intro r
          apply Formula.all hn u
          intro x
          apply Formula.all hn c
          intro z'
          apply pair hn (fun a b => a → b)
          · exact pair hn And (atom (A := P.Key) hn (.inr (.inl (r,x))))
              (fixed hn (P.on r x ∧ P.ownRow z' = some r))
          · unfold chosen
            apply Formula.any hn t
            exact fun i => atom (A := P.Key) hn (.inr (.inr (i,z')))
  · apply Formula.any hn h
    intro r
    apply Formula.any hn u
    intro x
    exact pair hn And (atom (A := P.Key) hn (.inr (.inl (r,x))))
      (fixed hn (P.ownRow z = some r ∧ P.on r x))

end ShortClauses.RecordData
