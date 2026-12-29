import Lax490680Proofs.Shuffles

namespace Lax490680Proofs

namespace Slots

/-- K indexes the exterior lists of one colour. -/
structure Geo (S C K Y : Type) where
  lift : S → Y → C → K
  allowed : S → C → Prop
  inj : ∀ s y, Function.Injective (lift s y)
  clash : ∀ s t c d y, s ≠ t → lift t y c = lift s y d → ¬ allowed s c
  same : ∀ s t u c d e i j, s ≠ t → s ≠ u →
    lift t i c = lift s i d → lift u j c = lift s j e → i = j

structure Packing {S C K Y : Type} (G : Geo S C K Y) (L : Type) (M : ℕ) where
  loc : K → L
  cap : ∀ l, ∃ E : Finset K, E.card ≤ M ∧ ∀ k, loc k = l → k ∈ E
  used : S → Y → L → Prop
  image : ∀ s y k, used s y (loc k) ↔ ∃ c, G.lift s y c = k

end Slots
