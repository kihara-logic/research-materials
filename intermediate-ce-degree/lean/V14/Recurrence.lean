module
public import V14.Observation

@[expose] public section

/-!
# Proposition 11. A correct prediction forces a new refinement

Suppose a partial computable predictor is correct at every positive input
where it halts. Agreement at i means that some j in [1,i] of the same
depth-2q type predicts exactly the number of refinements seen through i.
`match_re` in HFSplit/Prediction.lean semidecides agreement. V14/Main.lean
supplies E = J2 and one constant c, chosen before the type at n.

Read `proposition11_of_detection` below. For q ≥ max(1,c) apply Lemma 6
at depth 2q. If the type recurs and the prediction at n halts, some
agreement is detected. At the first detection b take the position i that
was actually detected. The count there must be final. Yet a later occurrence
s of the type contributes a refinement absent from every position through i.
Only i ≤ b is needed in this last step. The actual test also gives i < H_b.
-/

namespace V14Audit
open HFSplit Paper Classical
noncomputable section
set_option maxHeartbeats 2000000

open V14Comparison
variable {c : ℕ}

/-- If the prediction at n halts, wait for a recurrence i₀ ≥ n beyond a
stage attaining its value. This supplies one agreement to start the search. -/
theorem agreementAfterLast {a : Nat.Partrec.Code} (pred : predicts a)
    {q n : ℕ} (hq : 0 < q) (hn : 0 < n) (hr : Recurrent (2*q) n)
    (halts : (Nat.Partrec.Code.eval a (Encodable.encode (q,n))).Dom) :
    ∃ i₀ ≥ n, typ (2*q) n = typ (2*q) i₀ ∧ matchCount a (q,i₀) := by
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp halts
  obtain ⟨⟨t,ht⟩,hmax⟩ := pred q n v hq hn hv
  obtain ⟨i₀,hi,heq⟩ := hr (n+t)
  have hle := Finset.card_le_card (refs_mono (by omega : t ≤ i₀) q n)
  have cnt : (refs i₀ q i₀).card = v := by
    rw [← refs_congr heq]
    exact le_antisymm (hmax i₀) (ht ▸ hle)
  exact ⟨i₀,by omega,heq,n,hn,by omega,heq,by rw [cnt]; exact hv⟩

/-- Any agreement at i makes the count final. Its prediction may come
from any j ≤ i in the same class. Inclusion upgrades equal counts to equality. -/
theorem agreementIsFinal {a : Nat.Partrec.Code} (pred : predicts a)
    {q i : ℕ} (hq : 0 < q) (hit : matchCount a (q,i)) :
    refs i q i = finalCodes q i := by
  obtain ⟨j,hj,_,same,value⟩ := hit
  have correct := pred q j _ hq hj value
  have exactCount : Exact q i (refs i q i).card :=
    ⟨⟨i,rfl⟩,fun t => by rw [← refs_congr same t]; exact correct.2 t⟩
  have card : (finalCodes q i).card = (refs i q i).card := by
    rw [← refSet_card]
    exact (exact_iff q i _).mp exactCount
  exact Finset.eq_of_subset_of_card_le (fun _ h => mem_final.mpr ⟨i,h⟩) card.le

/-- The two sentences have different jobs. The type sentence supplies
`same`. The new sentence ψ separates s from every u ≤ i, so its refinement
belongs to the final set and was missing through i. -/
theorem laterRefinement {q i b s : ℕ} (hib : i ≤ b) (hbs : b < s)
    (same : typ (2*q) s = typ (2*q) i)
    (ψ : Form 0) (hd : ψ.depth ≤ 2*q+1)
    (cut : ∀ j, 0 < j → (ψ.holds j ↔ b < j)) :
    typ (2*q+1) s ∈ finalCodes q i ∧ typ (2*q+1) s ∉ refs i q i := by
  have ps : 0 < s := by omega
  refine ⟨mem_final.mpr ⟨s,mem_refs.mpr ⟨s,ps,le_rfl,same,rfl⟩⟩,?_⟩
  intro h
  obtain ⟨u,hu,hui,_,eq⟩ := mem_refs.mp h
  have yes := ((typ_iff hu).mp eq ψ hd).mpr ((cut s ps).mpr hbs)
  exact (not_lt_of_ge (hui.trans hib)) ((cut u hu).mp yes)

/-- Proposition 11, assuming the stage representation of agreement.
The bound max(1,c) is uniform over all recurrent types in the row. -/
theorem proposition11_of_detection {E : ℕ → ℕ → ℕ → Prop}
    {a : Nat.Partrec.Code} (pred : predicts a) (h6 : OneMore E c)
    (hE : ∀ q i, 0 < q → 0 < i → (matchCount a (q,i) ↔ ∃ t, i ≤ t ∧ E q i t)) :
    ∀ q ≥ max 1 c, ∀ n, 0 < n → Recurrent (2*q) n →
      ¬ (Nat.Partrec.Code.eval a (Encodable.encode (q,n))).Dom := by
  intro q hq n hn hr halts
  have pos : 0 < q := by omega
  -- Fix the type only after fixing the agreement test and its constant c.
  let θ := Form.scott (size n) (2*q) 0 []
  have spec (u) : θ.holds u ↔ typ (2*q) n = typ (2*q) u := Form.sat_scott rfl rfl
  obtain ⟨i₀,hni,same,agreement⟩ := agreementAfterLast pred pos hn hr halts
  obtain ⟨t,hit,seen⟩ := (hE q i₀ pos (hn.trans_le hni)).mp agreement
  -- Minimize the stage b = t_* over ALL positions of this type.
  have ex : ∃ b, ∃ i, 0 < i ∧ i ≤ b ∧ θ.holds i ∧ E q i b :=
    ⟨t,i₀,hn.trans_le hni,hit,(spec i₀).mpr same,seen⟩
  let b := Nat.find ex
  have hx : ∃ i, 0 < i ∧ i ≤ b ∧ θ.holds i ∧ E q i b := Nat.find_spec ex
  obtain ⟨ψ,hψ,cut⟩ := DepthComparison.boundary (θ := θ) h6
    (by omega : q+c ≤ 2*q) (Form.depth_scott _ _ _ _) (b := b)
    (fun _ h => Nat.find_min' ex h) hx
  -- The first detection may concern i ≠ i₀. Prove finality afresh at i.
  obtain ⟨i,hi,hib,hθ,he⟩ := hx
  have final := agreementIsFinal pred pos ((hE q i pos hi).mpr ⟨b,hib,he⟩)
  -- Recurrence supplies s > b. Both positions satisfy θ, only s satisfies ψ.
  obtain ⟨s,hbs,hns⟩ := hr b
  obtain ⟨belongs,missing⟩ := laterRefinement (q := q) hib hbs
    (hns.symm.trans ((spec i).mp hθ)) ψ hψ cut
  exact missing (final.symm ▸ belongs)

end
end V14Audit
