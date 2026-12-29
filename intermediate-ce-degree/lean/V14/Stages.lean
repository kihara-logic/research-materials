module
public import V14.Records

/- Statements about finite sets of theories, in the notation of §§3–5. -/
@[expose] public section

/-!
# The stage constructions written with sets of sentences

Use `mem_stageTypes` and `mem_stageRef` as the set comprehensions for
Types_d(t) and Ref_t(q,n). Restriction is onto by keeping the very same
position. On realized types, passing to codes preserves equality, strict
inclusion and counts. `paperStage_iff` gives equality of oracle answers
at every stage. It may therefore be used under negation.

`lemma67_paper` expresses the joint conclusion for one library and one
constant per matrix. `equation8_paper` expresses an injury as the appearance
of a genuinely new theory. The counting proof uses the finite codes.
-/
namespace V14Audit
open HFSplit V14Comparison Classical
noncomputable section

def stageTypes (r t : ℕ) : Finset (Set (Form 0)) :=
  (types r t).image (V14Comparison.realize r)

def stageRef (t q n : ℕ) : Finset (Set (Form 0)) :=
  (refs t q n).image (V14Comparison.realize (2*q+1))

theorem mem_stageTypes {r t S} : S ∈ stageTypes r t ↔
    ∃ i, 0 < i ∧ i ≤ t ∧ theory r i = S := by
  rw [stageTypes,Finset.mem_image]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨i,hi,ht,rfl⟩ := mem_types.mp hc
    exact ⟨i,hi,ht,(realize_typ hi).symm⟩
  · rintro ⟨i,hi,ht,rfl⟩
    exact ⟨_,mem_types.mpr ⟨i,hi,ht,rfl⟩,realize_typ hi⟩

theorem mem_stageRef {t q n S} : S ∈ stageRef t q n ↔
    ∃ i, 0 < i ∧ i ≤ t ∧ theory (2*q) i = theory (2*q) n ∧ theory (2*q+1) i = S := by
  rw [stageRef,Finset.mem_image]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨i,hi,ht,he,rfl⟩ := mem_refs.mp hc
    exact ⟨i,hi,ht,(theory_eq hi).mpr he,(realize_typ hi).symm⟩
  · rintro ⟨i,hi,ht,he,rfl⟩
    exact ⟨_,mem_refs.mpr ⟨i,hi,ht,(theory_eq hi).mp he,rfl⟩,realize_typ hi⟩

theorem stageRef_card (t q n) : (stageRef t q n).card = (refs t q n).card := by
  apply Finset.card_image_of_injOn
  intro c hc d hd
  obtain ⟨i,hi,_,_,rfl⟩ := mem_refs.mp hc
  obtain ⟨j,hj,_,_,rfl⟩ := mem_refs.mp hd
  rw [realize_typ hi,realize_typ hj]
  exact (theory_eq hi).mp

theorem stageTypes_sub {d t u} : stageTypes d t ⊆ stageTypes d u ↔ types d t ⊆ types d u := by
  constructor
  · intro h c hc
    obtain ⟨i,hi,ht,rfl⟩ := mem_types.mp hc
    obtain ⟨j,hj,hu,he⟩ := mem_stageTypes.mp (h (mem_stageTypes.mpr ⟨i,hi,ht,rfl⟩))
    exact mem_types.mpr ⟨j,hj,hu,(theory_eq hj).mp he⟩
  · intro h S hs
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨c,h hc,rfl⟩

theorem stageTypes_eq {d t u} :
    stageTypes d t = stageTypes d u ↔ types d t = types d u := by
  rw [Finset.Subset.antisymm_iff,Finset.Subset.antisymm_iff,stageTypes_sub,stageTypes_sub]

/-- The restriction of a type to sentences of depth at most r. -/
def restrictTo (r : ℕ) (S : Set (Form 0)) := {p ∈ S | p.depth ≤ r}

theorem restriction_onto {r d} (hr : r ≤ d) (t) :
    (stageTypes d t).image (restrictTo r) = stageTypes r t := by
  have h (i) : restrictTo r (theory d i) = theory r i := by
    ext p
    exact ⟨fun ⟨⟨_,hp⟩,hd⟩ => ⟨hd,hp⟩,fun ⟨hd,hp⟩ => ⟨⟨hd.trans hr,hp⟩,hd⟩⟩
  ext S
  rw [Finset.mem_image,mem_stageTypes]
  constructor
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨i,hi,ht,rfl⟩ := mem_stageTypes.mp hT
    exact ⟨i,hi,ht,(h _).symm⟩
  · rintro ⟨i,hi,ht,rfl⟩
    exact ⟨_,mem_stageTypes.mpr ⟨i,hi,ht,rfl⟩,h _⟩

def paperStage (t x : ℕ) := K x ≤ (stageRef t (Q x) (N x)).card
theorem paperStage_iff (t x) : paperStage t x ↔ stage t x := by
  rw [paperStage,stageRef_card,stage]

theorem stages :
    (∀ x, ¬ paperStage 0 x) ∧
    (∀ t x, paperStage t x → paperStage (t+1) x) ∧
    PrimrecRel paperStage ∧ (∀ x, Split x ↔ ∃ t, paperStage t x) := by
  rw [show paperStage = stage from funext fun t => funext fun x => propext (paperStage_iff t x)]
  exact ⟨fun x => by simp [stage,refs,K],fun t _ => stage_mono (Nat.le_succ t),prStage,
    fun _ => Iff.rfl⟩

theorem lemma5_paper {t u d q} (ht : t ≤ u) (hs : stageTypes d t = stageTypes d u)
    (hd : 2*q+1 ≤ d) (n) : stageRef t q n = stageRef u q n := by
  rw [stageRef,stageRef,low ht (stageTypes_eq.mp hs) hd]

theorem high_paper {d z q n} (h : Separates d z) (hq : d+1 ≤ 2*q)
    (hn : 0 < n) (hnz : n ≤ z) : stageRef z q n = refSet q n := by
  rw [stageRef,refSet,high_final h hq hn hnz]

def witnessAt {n} (p : BF (n+1)) (e t : ℕ) (w : Fin n → ℕ) :=
  64 ≤ t ∧ small e w (t/16) ∧ p.sat (fun _ => True) (paperStage t) (env e w)

theorem witnessAt_iff {n} (p : BF (n+1)) (e t w) :
    witnessAt p e t w ↔ works (semantic p) e t w := by
  rw [witnessAt,show paperStage t = stage t from funext fun x => propext (paperStage_iff t x),
    ← height_iff]
  rfl

/-- The indexed event of (2) requires all three of e,i,w to fit. -/
def indexedWitnessAt {n} (p : BF (n+2)) (e i t : ℕ) (w : Fin n → ℕ) :=
  64 ≤ t ∧ (∀ j, env2 e i w j < level (t/16)) ∧
    p.sat (fun _ => True) (paperStage t) (env2 e i w)

theorem indexedWitnessAt_iff {n} (p : BF (n+2)) (e i t) :
    (∃ w, indexedWitnessAt p e i t w) ↔ J2 p e i t := by
  unfold indexedWitnessAt
  rw [show paperStage t = stage t from funext fun x => propext (paperStage_iff t x)]
  exact ⟨fun ⟨w,ht,hw⟩ => ⟨ht,w,hw⟩,fun ⟨ht,w,hw⟩ => ⟨w,ht,hw⟩⟩

/-- Lemma 6 with the actual formula (4) and stage oracle in both cases.
The library precedes the matrix. The formula depends only on this library,
the matrix, e and θ. The depth budget r and the ambient position s occur
only in the specification. Compare the scopes of i on the right. -/
theorem lemma6_paper : ∃ L : Library,
    (∀ n (δ : BF (n+1)) e r, e + L.c1 δ ≤ r → ∀ θ : Form 0, θ.depth ≤ r →
      let ψ := observingSentence (L.test1 δ) e θ
      ψ.depth ≤ r+1 ∧ ∀ s, 0 < s → (ψ.holds s ↔
        ∃ t < s, ∃ i, 0 < i ∧ i ≤ t ∧ θ.holds i ∧ ∃ w, witnessAt δ e t w)) ∧
    (∀ n (δ : BF (n+2)) e r, e + L.c2 δ ≤ r → ∀ θ : Form 0, θ.depth ≤ r →
      let ψ := observingSentence (L.test2 δ) e θ
      ψ.depth ≤ r+1 ∧ ∀ s, 0 < s → (ψ.holds s ↔
        ∃ t < s, ∃ i, 0 < i ∧ i ≤ t ∧ θ.holds i ∧ ∃ w, indexedWitnessAt δ e i t w)) := by
  obtain ⟨L⟩ := library
  refine ⟨L,?_,?_⟩
  · intro n δ e r hr θ hd
    have fits (a _i t : ℕ) (h : J (semantic δ) a t) : a ≤ t/16 := by
      obtain ⟨w,_,hh,_⟩ := h
      exact (((semantic δ).input a w).trans_le hh).le
    obtain ⟨depth,spec⟩ := observe_spec (L.inspect1 δ) fits hr hd
    refine ⟨depth,fun s hs => (spec s hs).trans ?_⟩
    -- Use the very same t, position and witness on the two representations.
    apply exists_congr
    intro t
    have atTime : J (semantic δ) e t ↔ ∃ w, witnessAt δ e t w :=
      exists_congr fun w => (witnessAt_iff δ e t w).symm
    exact and_congr_right fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl atTime))
  · intro n δ e r hr θ hd
    have fits (a i t) (h : J2 δ a i t) : a ≤ t/16 :=
      ((event2_iff δ a i t).mp h).2.1.le
    obtain ⟨depth,spec⟩ := observe_spec (L.inspect2 δ) fits hr hd
    refine ⟨depth,fun s hs => (spec s hs).trans ?_⟩
    -- In this case the witness test itself has i as an argument.
    exact exists_congr fun t => and_congr_right fun _ => exists_congr fun i =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (indexedWitnessAt_iff δ e i t).symm))

/-- The *same* c in Lemmas 6 and 7, with the witness fixed before u. -/
theorem lemma67_paper : ∃ L : Library, ∀ n (p : BF (n+1)),
    Detect (semantic p) (L.c1 p) ∧
    ∀ e d t, e + L.c1 p ≤ d → (∃ l, d = 2*l+1) → (∃ w, witnessAt p e t w) →
      ∃ w, witnessAt p e t w ∧
        ∀ u ≥ t, stageTypes d t = stageTypes d u → witnessAt p e u w := by
  obtain ⟨L,h⟩ := same_constant
  refine ⟨L,fun n p => ⟨(h n p).1,?_⟩⟩
  rintro e d t he hd ⟨w,hw⟩
  obtain ⟨v,hv,hfuture⟩ := (h n p).2 e d t he hd ⟨w,(witnessAt_iff ..).mp hw⟩
  exact ⟨v,(witnessAt_iff ..).mpr hv,fun u hu hs =>
    (witnessAt_iff ..).mpr (hfuture u hu (stageTypes_eq.mp hs))⟩

theorem equation8_paper {n c e t} {p : BF (n+1)} (h6 : Detect (semantic p) c)
    (h : drop (semantic p) e t) :
    stageTypes (Paper.d c e) t ⊂ stageTypes (Paper.d c e) (t+1) :=
  ⟨stageTypes_sub.mpr (eq8 h6 h).1,fun hs => (eq8 h6 h).2 (stageTypes_sub.mp hs)⟩

end
end V14Audit
