module
public import V14.Bridges

/- The finite partial functions in (7) for the project's oracle numbering.
   A program can use a finite prefix that is present in a larger graph.
   No condition is imposed on the domain of the extra entries. -/
@[expose] public section

/-!
# Equation (7) and Proposition 8. From a finite computation to superlowness

Read `proposition8_paper` first for the three steps. Its one input from
this file is `equation7_paper`. To establish (7) the machine convention
requires a short translation. A successful computation on input e reads
a finite prefix. Allow the graph σ to give any further answers, even on a
disconnected domain. Test single-valuedness by extending σ to a prefix l
(`graph_iff`). Separately ask for a prefix m actually used by the program,
contained in σ (`covers`). The two prefixes need not be the same.

Both checks are independent of the final oracle. Thus `onGraph_re` gives
a c.e. condition R(e,σ). With agreement on σ one can recover the finite
computation, and conversely its own prefix suffices (`record_iff`). Now
`records_matrix` supplies the two bounded conjuncts ρ and κ, uniformly in A.
The witness w consists of σ and the certificate for R.
-/
namespace V14Comparison
open HFSplit V14Audit HF14 Classical Nat.Partrec Nat.Partrec.Code
noncomputable section
set_option maxHeartbeats 1400000

def graphAt (l σ : ℕ) := ∀ z, B σ z → ∃ i < (L l).length, z = entry l i
def covers (m σ : ℕ) := ∀ i < (L m).length, B σ (entry m i)

theorem graph_well {l σ} (h : graphAt l σ) : wellFormed σ := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := h _ hz
  exact ⟨i,(L l).getD i false,rfl⟩

/-- The auxiliary prefix bound does not restrict the domain of the graph.
    It is equivalent to well-formedness and single-valuedness. -/
theorem graph_iff (σ) : (∃ l, graphAt l σ) ↔ wellFormed σ ∧
    ∀ i b c, B σ (cell i b) → B σ (cell i c) → b = c := by
  constructor
  · rintro ⟨l,h⟩
    have value (i b) (hb : B σ (cell i b)) : b = (L l).getD i false := by
      obtain ⟨j,_,he⟩ := h _ hb
      obtain ⟨hq,hv⟩ := kp_inj he
      obtain ⟨h1,h2⟩ := kp_inj hq
      have hij : i = j := by
        rw [← query_decode i,← query_decode j,ord_strict.injective h1,
          ord_strict.injective (kp_inj h2).1,ord_strict.injective (kp_inj h2).2]
      subst j
      have ht : b.toNat = ((L l).getD i false).toNat := ord_strict.injective hv
      cases b <;> cases he : (L l).getD i false <;> simp_all
    exact ⟨graph_well h,fun i b c hb hc => (value i b hb).trans (value i c hc).symm⟩
  · rintro ⟨hs,unique⟩
    let T := (Finset.range σ).filter (B σ)
    choose ix bx hx using fun z : T => hs z.val (Finset.mem_filter.mp z.property).2
    let m := Finset.univ.sup ix + 1
    let A : Oracle := fun i => B σ (cell i true)
    have ha : agrees σ A := by
      intro i b hb
      cases b
      · have hn : ¬ A i := fun h => Bool.false_ne_true (unique i false true hb h)
        simp [bit,hn]
      · have hp : A i := hb
        simp [bit,hp]
    let l := Encodable.encode (initial A m)
    have hl : L l = initial A m := by simp [l,L]
    refine ⟨l,fun z hz => ?_⟩
    let x : T := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mem_smaller hz),hz⟩⟩
    have hi : ix x < m := Nat.lt_succ_of_le (Finset.le_sup (f := ix) (Finset.mem_univ x))
    have he : z = cell (ix x) (bx x) := hx x
    refine ⟨ix x,by simpa [hl,initial] using hi,?_⟩
    rw [he,ha (ix x) (bx x) (he ▸ hz)]
    simp [cell,entry,val,hl,initial,List.getD_eq_getElem?_getD,hi]

open Primrec in
theorem prGraphAt : PrimrecRel graphAt := by
  have hp : PrimrecPred fun p : ℕ × ℕ =>
      ¬ ∃ z < p.2, B p.2 z ∧ ¬ ∃ i < (L p.1).length, z = entry p.1 i := by
    apply PrimrecPred.not;apply prExists snd
    apply (Primrec.eq.comp (prBit.comp (snd.comp fst) snd) (const true)).and
    apply PrimrecPred.not;apply prExists (list_length.comp (prL.comp (fst.comp fst)))
    exact Primrec.eq.comp (snd.comp fst) (prEntry.comp (fst.comp (fst.comp fst)) snd)
  apply hp.of_eq;intro p
  exact ⟨fun h z hz => by_contra fun hh => h ⟨z,mem_smaller hz,hz,hh⟩,
    by rintro h ⟨z,_,hz,hh⟩;exact hh (h z hz)⟩

open Primrec in
theorem prCovers : PrimrecRel covers := by
  have h : PrimrecPred fun p : ℕ × ℕ =>
      ¬ ∃ i < (L p.1).length, ¬B p.2 (entry p.1 i) := by
    apply PrimrecPred.not;apply prExists (list_length.comp (prL.comp fst))
    exact (Primrec.eq.comp (prBit.comp (snd.comp fst) (prEntry.comp (fst.comp fst) snd))
      (const true)).not
  apply h.of_eq;intro p;simp [covers]

def partialGraph (σ : ℕ) := wellFormed σ ∧
  ∀ i b c, B σ (cell i b) → B σ (cell i c) → b = c

def onGraph (p : ℕ × ℕ) := partialGraph p.2 ∧ ∃ m, covers m p.2 ∧
  (eval (Denumerable.ofNat Code p.1) (Encodable.encode (p.1,L m))).Dom

theorem onGraph_well (e σ) (h : onGraph (e,σ)) : wellFormed σ := by
  exact h.1.1

open Primrec in
theorem onGraph_re : REPred onGraph := by
  let F (p : ℕ × ℕ) (z : ℕ) := graphAt z.unpair.1 p.2 ∧ covers z.unpair.2.unpair.1 p.2 ∧
    (evaln z.unpair.2.unpair.2 (Denumerable.ofNat Code p.1)
       (Encodable.encode (p.1,L z.unpair.2.unpair.1))).isSome = true
  have hp : PrimrecRel F := by
    have e : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := fst.comp fst
    have w : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2.unpair.2.unpair) :=
      unpair.comp (snd.comp (unpair.comp snd))
    apply (prGraphAt.comp (fst.comp (unpair.comp snd)) (snd.comp fst)).and
    apply (prCovers.comp (fst.comp w) (snd.comp fst)).and
    exact Primrec.eq.comp (option_isSome.comp (primrec_evaln.comp (Primrec.pair
      (Primrec.pair (snd.comp w) ((Primrec.ofNat Code).comp e))
      (Primrec.encode.comp (Primrec.pair e (prL.comp (fst.comp w))))))) (Primrec.const true)
  apply (reExists hp).of_eq;intro p
  constructor
  · rintro ⟨z,hg,hc,ht⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht
    exact ⟨(graph_iff _).mp ⟨_,hg⟩,_,hc,Part.dom_iff_mem.mpr ⟨v,evaln_sound hv⟩⟩
  · rintro ⟨hs,m,hc,h⟩
    obtain ⟨l,hg⟩ := (graph_iff _).mpr hs
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,ht⟩ := evaln_complete.mp hv
    refine ⟨Nat.pair l (Nat.pair m t),?_⟩
    simp only [F,Nat.unpair_pair]
    exact ⟨hg,hc,Option.isSome_iff_exists.mpr ⟨v,ht⟩⟩

theorem record_iff (A e) : fromRecords onGraph A e ↔ Jump A e := by
  rw [finite_jump]
  constructor
  -- Restrict to the finite prefix actually used. Extra entries disappear.
  · rintro ⟨σ,⟨hg,m,hc,he⟩,ha⟩
    obtain ⟨τ,hτ⟩ := finite_image (L m).length (entry m)
    have ok := (checks_sparse hg.1 A).mpr ha
    refine ⟨τ,⟨m,hτ,he⟩,fun z hz => ok _ ?_⟩
    obtain ⟨i,hi,rfl⟩ := (hτ _).mp hz
    exact hc i hi
  -- In the other direction the entire prefix is already a partial graph.
  · rintro ⟨σ,⟨l,hl,he⟩,hc⟩
    have hg : graphAt l σ := fun z => (hl z).mp
    exact ⟨σ,⟨(graph_iff _).mp ⟨l,hg⟩,l,fun i hi => (hl _).mpr ⟨i,hi,rfl⟩,he⟩,
      (checks_sparse (graph_well hg) A).mp hc⟩

theorem equation7_paper :
    ∃ ρ κ : BF 3, freeOfOracle ρ ∧ ∀ A e, Jump A e ↔
      ∃ w : Fin 2 → ℕ, (BF.conj ρ κ).sat (fun _ => True) A (env e w) := by
  obtain ⟨ρ,κ,free,check⟩ := records_matrix onGraph_re onGraph_well
  exact ⟨ρ,κ,free,fun A e => (record_iff A e).symm.trans (check A e)⟩

open Paper in
/-- Proposition 8. A single matrix simultaneously gives an effective
approximation, a bound for every initial segment, and the correct limit.
The truth table queries Halt. In particular Halt cannot reduce to Split. -/
theorem proposition8_paper :
    (∃ p : BF 3, ∃ c, PrimrecRel (J (semantic (n := 2) p)) ∧
      Detect (semantic p) c ∧
      (∀ A e, Jump A e ↔ ∃ w : Fin 2 → ℕ, p.sat (fun _ => True) A (env e w)) ∧
      (∀ e t, count (drop (semantic p) e) t ≤ g c e) ∧
      (∀ e t, count (change (semantic p) e) t ≤ limit c e) ∧
      (∀ e, ∃ b, ∀ t ≥ b, J (semantic p) e t ↔ Jump Split e)) ∧
    TruthTable (Jump Split) Halt ∧ ¬ Turing Halt Split := by
  -- (7) Fix δ(e,σ,b) once for all oracles, before choosing any stage.
  -- Here n = 2 counts the two components of w. There is no index slot i.
  obtain ⟨ρ,κ,_,h7⟩ := equation7_paper
  let δ : BF (2+1) := .conj ρ κ
  let M := semantic (n := 2) δ
  obtain ⟨L,common⟩ := same_constant
  let c := L.c1 δ
  have h6 : Detect M c := (common 2 δ).1
  have decidableStage : PrimrecRel (J M) := prJ δ
  -- 1. Counting injuries. Use (8) at d(e), the least odd depth ≥ e+c.
  -- An injury loses every witness. Each costs a new type after the first.
  have injuries : ∀ e t, count (drop M e) t ≤ g c e := injury_bound h6
  -- 2. Convergence. A final witness eventually fits. In the converse
  -- direction Lemma 7 fixes a single witness through all later stages.
  -- Apply (7) to the final oracle only after this limit argument.
  have conv (e) : ∃ b, ∀ t ≥ b, J M e t ↔ Jump Split e := by
    obtain ⟨b,hb⟩ := convergence h6 e
    exact ⟨b,fun t ht => (hb t ht).trans (h7 Split e).symm⟩
  -- 3. Ask whether there were at least k changes for k = 1,...,2g(e)+1.
  -- The bit starts at zero, so the number of yes answers gives it modulo two.
  have bound : ∀ e t, count (change M e) t ≤ limit c e := change_bound h6
  have tt : TruthTable (Jump Split) Halt := truthTableOfChanges decidableStage bound conv
  -- Otherwise jump monotonicity would give Halt' ≤_T Split' ≤_T Halt.
  exact ⟨⟨δ,c,decidableStage,h6,h7,injuries,bound,conv⟩,tt,Paper.below tt⟩

end
end V14Comparison
