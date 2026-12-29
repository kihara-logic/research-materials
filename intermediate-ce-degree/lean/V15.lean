module
public import V14
public import NonKTrivial

@[expose] public section
/-!
# An intermediate c.e. degree from the finite cumulative hierarchy (v15)

Definition 1 and the two degree bounds are in V14.lean. The extra
conclusion of Theorem 2 has its own proof in NonKTrivial.lean.
They meet here through exactly the same set of coded triples.
The initial segment starts at query code 0. No change of coding or
degree-equivalence argument is used when passing to the new conclusion.
-/
namespace V15
open V14Audit HFSplit
theorem split_eq : paperSplit = Split :=
  funext fun x => propext (paperSplit_iff x)

theorem proposition13 {U} (h : NK.Optimal U) :
    NK.Estimates h paperSplit ∧ ¬ NK.Trivial h paperSplit := by
  rw [split_eq]
  exact ⟨NK.proposition13 h, NK.nonKTrivial h⟩

theorem theorem2 :
    REPred paperSplit ∧ degree empty < degree paperSplit ∧ degree paperSplit < degree Halt ∧
      TruthTable (Jump paperSplit) Halt ∧ ¬ NK.KTrivial paperSplit := by
  obtain ⟨ce,lo,hi,tt⟩ := theorem2_paper
  exact ⟨ce,lo,hi,tt,(proposition13 NK.optimal).2⟩

theorem theorem2_diagonal :
    REPred paperSplit ∧ degree empty < degree paperSplit ∧ degree paperSplit < degree V14Comparison.diag ∧
      TruthTable (Jump paperSplit) V14Comparison.diag ∧ ¬ NK.KTrivial paperSplit := by
  obtain ⟨ce,lo,hi,tt⟩ := V14Audit.theorem2_diagonal
  exact ⟨ce,lo,hi,tt,(proposition13 NK.optimal).2⟩
end V15

namespace V15
open HFSplit V14Comparison V14Audit NK Classical

/-- The number of realized *theories* at the stage is the computable
count used by the string construction. Realization is injective on
the codes actually present. -/
theorem stage_count (q t) : (stageTypes (2*q) t).card = cnt q t := by
  apply Finset.card_image_of_injOn
  intro a ha b hb
  obtain ⟨i,hi,_,rfl⟩ := mem_types.mp ha
  obtain ⟨j,hj,_,rfl⟩ := mem_types.mp hb
  rw [realize_typ hi,realize_typ hj]
  exact (theory_eq hi).mp

/-- N_q is the eventual count and every theory occurs by this stage.
This stage is an existence witness, never an input to the algorithm. -/
theorem number_spec (q) :
    q ≤ number q ∧ ∃ t, (∀ v ≥ t, (stageTypes (2*q) v).card = number q) ∧
      ∀ S, S ∈ stageTypes (2*q) t ↔ ∃ i, 0 < i ∧ theory (2*q) i = S := by
  refine ⟨lower q,stop q,fun v hv => (stage_count q v).trans (fixed hv),fun S => ?_⟩
  constructor
  · intro h
    obtain ⟨i,hi,_,e⟩ := mem_stageTypes.mp h
    exact ⟨i,hi,e⟩
  · rintro ⟨i,hi,rfl⟩
    have e : stageTypes (2*q) (stop q) = stageTypes (2*q) (stop q+i) :=
      stageTypes_eq.mpr (Nat.find_spec (stabilize (2*q)) _ (Nat.le_add_right ..))
    rw [e]
    exact mem_stageTypes.mpr ⟨i,hi,by omega,rfl⟩

/-- Lemma 12 with hypotheses stated as equality of bounded theories.
Choose the function of two arguments first. The last threshold is
uniform over all pairs of levels and does not affect convergence. -/
theorem lemma12 {M} (h : Optimal M) :
    ∃ F : ℕ → ℕ → ℕ, Primrec₂ F ∧ (∀ q, Monotone (F q)) ∧
    (∀ q, 0 < q → ∃ z, len z = number q ∧ number q ≤ complexity h z ∧
      ∃ t, ∀ s ≥ t, F q s = z) ∧
    ∃ b, ∀ q ≥ b, ∀ s v, 0 < s → 0 < v →
      theory (2*q+1) s = theory (2*q+1) v → F q s = F q v := by
  obtain ⟨F,b,hf,hm,hl,he⟩ := NK.lemma12 h
  exact ⟨F,hf,hm,hl,b,fun q hq s v hs hv e => he q hq s v hs hv ((theory_eq hs).mp e)⟩
end V15
