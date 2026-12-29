module

public import HFSplit.Tables
public import HFSplit.Split

@[expose] public section

/-!
# Game histories

The first list records the left structure, the second the right, independently
of who moved first in a round. After r−k rounds both lengths are r−k.
Consing one pair decreases k by one. This invariant permits induction on k
in `V14Audit.family_sound`.
-/
/-! Semantic verification of the game table in Section 4.
Environments store the most recent choice first, matching de Bruijn indices. -/
namespace HFSplit
namespace Game

structure Valid (N M r k : ℕ) (x y : Env) : Prop where
  left : x.length + k = r
  right : y.length + k = r
  xs : ∀ u ∈ x, u < N
  ys : ∀ v ∈ y, v < M

variable {a N M r k : ℕ} {x y : Env}

theorem Valid.extend (h : Valid N M r (k+1) x y) {u v} (hu : u < N) (hv : v < M) :
    Valid N M r k (u::x) (v::y) := by
  obtain ⟨hx,hy,hs,ht⟩ := h
  constructor
  · rw [List.length_cons]; omega
  · rw [List.length_cons]; omega
  · simpa [hu] using hs
  · simpa [hv] using ht

end Game
end HFSplit
