module
public import HFSplit.Arithmetic
public import HFSplit.Prediction
public import HFSplit.Jump
public section

/-!
# Positive triples and comparisons

This is the public interface to the coding lemmas. For q,n,k ≥ 1,
`split_query` restates Definition 1 using k positions indexed from zero.
`prAgreement` decides bounded-depth equivalence uniformly. Read V14.lean
for the formulation in terms of sets of sentences and the degree theorem.
-/
namespace HFSplit
theorem query_decode (x) : query (Q x) (N x) (K x) = x := by
  simp [query,Q,N,K]

/-- The input and conclusion in the notation of the paper, for positive q,n,k. -/
theorem split_query {q n k : ℕ} (hq : 0 < q) (hn : 0 < n) (hk : 0 < k) :
    Split (query q n k) ↔
      ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ Same (2*q) (f i) n) ∧
        ∀ i j, i ≠ j → ¬ Same (2*q+1) (f i) (f j) := by
  obtain ⟨hQ,hN,hK⟩ := decode_query hq hn hk
  rw [split_iff,hQ,hN,hK]
  rfl

/-- Uniform decidability of depth agreement, restricted to positive levels. -/
theorem prAgreement : PrimrecPred fun p : ℕ × ℕ × ℕ =>
    Same p.1 (p.2.1+1) (p.2.2+1) := by
  open Primrec in
    have h : PrimrecPred fun p : ℕ × ℕ × ℕ =>
        typ p.1 (p.2.1+1) = typ p.1 (p.2.2+1) :=
      Primrec.eq.comp (prTyp.comp fst (succ.comp (fst.comp snd)))
        (prTyp.comp fst (succ.comp (snd.comp snd)))
    exact h.of_eq fun _ => typ_iff (Nat.succ_pos _)

end HFSplit
