module
public import HFSplit
public import Mathlib.Order.Interval.Finset.Nat

/- Theories, the terminal refinement set, and the high-depth case of Lemma 7. -/
@[expose] public section

/-!
# Passing from finite codes to actual sets of sentences

`theory r i` contains every sentence of depth at most r true at position i.
Each realized code determines one theory. This gives injectivity where it
is needed for counting. `finalCodes` ranges over the bounded set of codes
seen at some stage. `exact_iff` identifies the attained maximum with the
cardinality of `refSet`. In the high-depth case of Lemma 7, `high_final`
uses a separating sentence to force every representative to occur by z.
-/
open HFSplit Classical
namespace V14Comparison
noncomputable section
set_option maxHeartbeats 1200000

/-- The theory as an actual set of sentences, with the depth bound included. -/
def theory (r n : ℕ) : Set (Form 0) := {p | p.depth ≤ r ∧ p.holds n}

theorem theory_eq {r n m : ℕ} (hn : 0 < n) :
    theory r n = theory r m ↔ typ r n = typ r m := by
  rw [typ_iff hn]
  constructor
  · intro h p hp
    have he : p ∈ theory r n ↔ p ∈ theory r m := by rw [h]
    exact ⟨fun a => (he.mp ⟨hp,a⟩).2, fun a => (he.mpr ⟨hp,a⟩).2⟩
  · intro h
    ext p
    exact and_congr_right (fun hp => h p hp)

def realize (r c : ℕ) : Set (Form 0) :=
  {p | ∃ i, 0 < i ∧ typ r i = c ∧ p ∈ theory r i}

theorem realize_typ {r i : ℕ} (hi : 0 < i) : realize r (typ r i) = theory r i := by
  ext p
  constructor
  · rintro ⟨j,hj,he,hp⟩
    rwa [← (theory_eq hj).mpr he]
  · exact fun hp => ⟨i,hi,rfl,hp⟩

def finalCodes (q n : ℕ) :=
  (Finset.range (cap (2*q+1))).filter fun c => ∃ t, c ∈ refs t q n

theorem mem_final {q n c : ℕ} : c ∈ finalCodes q n ↔ ∃ t, c ∈ refs t q n := by
  rw [finalCodes, Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨t,h⟩
  obtain ⟨i,_,_,_,rfl⟩ := mem_refs.mp h
  exact Finset.mem_range.mpr (typ_lt _ _)

theorem eventually_final (q n) : ∃ t, ∀ u ≥ t, refs u q n = finalCodes q n := by
  obtain ⟨t,h⟩ := stabilize (2*q+1)
  refine ⟨t,fun u hu => Finset.Subset.antisymm (fun c hc => mem_final.mpr ⟨u,hc⟩) ?_⟩
  intro c hc
  obtain ⟨v,hv⟩ := mem_final.mp hc
  have h' : types (2*q+1) u = types (2*q+1) (max u v) :=
    (h u hu).symm.trans (h _ (hu.trans (le_max_left _ _)))
  rw [low (le_max_left u v) h' le_rfl n]
  exact refs_mono (le_max_right u v) _ _ hv

/-- Exactly the set of theories in the paper, finitely represented. -/
def refSet (q n : ℕ) : Finset (Set (Form 0)) :=
  (finalCodes q n).image (realize (2*q+1))

theorem refSet_spec (q n) (S : Set (Form 0)) :
    S ∈ refSet q n ↔ ∃ i, 0 < i ∧ theory (2*q) i = theory (2*q) n ∧
      theory (2*q+1) i = S := by
  rw [refSet,Finset.mem_image]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨t,ht⟩ := mem_final.mp hc
    obtain ⟨i,hi,_,he,rfl⟩ := mem_refs.mp ht
    exact ⟨i,hi,(theory_eq hi).mpr he,(realize_typ hi).symm⟩
  · rintro ⟨i,hi,he,rfl⟩
    exact ⟨_,mem_final.mpr ⟨i,mem_refs.mpr ⟨i,hi,le_rfl,(theory_eq hi).mp he,rfl⟩⟩,realize_typ hi⟩

theorem refSet_card (q n) : (refSet q n).card = (finalCodes q n).card := by
  apply Finset.card_image_of_injOn
  intro c hc d hd
  obtain ⟨t,ht⟩ := mem_final.mp hc
  obtain ⟨u,hu⟩ := mem_final.mp hd
  obtain ⟨i,hi,_,_,rfl⟩ := mem_refs.mp ht
  obtain ⟨j,hj,_,_,rfl⟩ := mem_refs.mp hu
  rw [realize_typ hi,realize_typ hj]
  exact (theory_eq hi).mp

theorem exact_iff (q n v) : Exact q n v ↔ (refSet q n).card = v := by
  rw [refSet_card]
  obtain ⟨t,h⟩ := eventually_final q n
  have le (u) : (refs u q n).card ≤ (finalCodes q n).card :=
    Finset.card_le_card (fun c hc => mem_final.mpr ⟨u,hc⟩)
  constructor
  · rintro ⟨⟨u,rfl⟩,hb⟩
    exact le_antisymm (by rw [← h t le_rfl];exact hb _) (le u)
  · rintro rfl
    exact ⟨⟨t,congrArg Finset.card (h _ le_rfl)⟩,le⟩

theorem split_card {q n k} (hq : 0 < q) (hn : 0 < n) (hk : 0 < k) :
    Split (query q n k) ↔ k ≤ (refSet q n).card := by
  obtain ⟨a,b,c⟩ := decode_query hq hn hk
  obtain ⟨⟨t,ht⟩,hb⟩ := (exact_iff q n _).mpr rfl
  simp only [Split,stage,a,b,c]
  exact ⟨fun ⟨u,hu⟩ => hu.trans (hb u),fun h => ⟨t,ht.symm ▸ h⟩⟩

theorem recurrent_iff {n} (hn : 0 < n) (d) :
    Recurrent d n ↔ {s | 0 < s ∧ theory d n = theory d s}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h t
    obtain ⟨s,hs,he⟩ := h t
    exact ⟨s,⟨by omega,(theory_eq hn).mpr he⟩,hs⟩
  · intro h t
    obtain ⟨s,⟨_,he⟩,hs⟩ := h t
    exact ⟨s,hs,(theory_eq hn).mp he⟩

/-- In the high-depth half of Lemma 7, the entire set is already final. -/
theorem high_final {d z q n} (h : Separates d z) (hq : d+1 ≤ 2*q)
    (hn : 0 < n) (hnz : n ≤ z) : refs z q n = finalCodes q n := by
  refine Finset.Subset.antisymm (fun c hc => mem_final.mpr ⟨z,hc⟩) ?_
  intro c hc
  obtain ⟨u,hu⟩ := mem_final.mp hc
  obtain ⟨j,hj,_,he,hc'⟩ := mem_refs.mp hu
  have hjz : j ≤ z := le_of_not_gt fun hgt => h n hn hnz j hgt (restrict hn hq he.symm)
  exact mem_refs.mpr ⟨j,hj,hjz,he,hc'⟩

end
end V14Comparison
