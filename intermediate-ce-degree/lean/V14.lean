module
public import V14.Stages

/- Definition 1, Theorem 2 and the two applications of Lemma 6 in v14. -/
@[expose] public section

/-!
# Even levels of the finite cumulative hierarchy

Start at `theorem2_paper` below. Read `paper_ce` for enumerability,
`V14Comparison.proposition8_paper` for superlowness and incompleteness,
and `noncomputable_paper` for the strict lower bound. The argument uses
one sentence construction twice. The guide below gives the mathematical
order. The imports put the supporting constructions before their uses.

## What is being decided?

V₀ is empty and V_(a+1) is the power set of V_a. Position i ≥ 1 denotes
(V_(2i), ∈). Each hereditarily finite set is coded by the natural number
whose set bits are its members' codes. Thus V_a consists of the codes
below `level a`, `size i` is level(2i), and `domain i` names V_(2i) as
an object of a later level. A natural number m used as an ordinal has
code `ord m`. A stage t includes all positions from 1 through t.

Write T_r(i) = `theory r i` for the true sentences of quantifier depth
at most r. For q,n,k ≥ 1 ask whether T_(2q)(n) has at least k distinct
extensions to depth 2q+1 among these levels. In (1), `positions` asks for
k witnesses. Equivalently count the set `refSet q n` (`positions_card`).
`query` codes a positive triple as one natural number, decoded by Q,N,K.
The resulting set S is `paperSplit`. Its stage version S_t = `paperStage t`
uses the extensions realized through t, including when n > t.

The conclusion is that S is computably enumerable, ∅ <_T S <_T ∅′,
and S′ ≤_tt ∅′ (superlowness). The last reduction computes its entire
finite list of questions and a Boolean rule on replies from the input.

## The common argument

* Example 3 (V14/Example.lean) uses one quantifier shared by two independent
  tests. This explains the depth calculation in (4).
* Lemma 4 (HFSplit/Codes.lean and Logic.lean) codes an atomic diagram by
  bits and each successive type by a set of extension codes. Equality of
  `typ r` is equality of T_r. `Form.scott` names a given type at depth ≤ r.
  `lemma4_theories` bounds the number of realized theories. At a finite
  stage these codes can be computed and counted. See V14/Stages.lean for
  the set versions `stageTypes` and `stageRef` and Lemma 5 on restriction.
* For Lemma 6 (V14/Observation.lean), let H_t = ⌊t/16⌋. The event (2) at
  t ≥ 64 has a bounded witness in V_(H_t) evaluated with S_t. In V_(2s)
  the certificate (3) checks an earlier t < s at a position i ≤ t.
  In (4) choose the earlier domain U = V_(2i) once. Test θ relativized
  to U and the certificate side by side. Their depths combine by maximum.
  For depth(θ) ≤ r and e+c_δ ≤ r the resulting ψ has depth ≤ r+1.
  If the first successful stage is b, ψ holds exactly at positions s > b.
  `lemma6_paper` in Stages.lean displays the constructed ψ in both cases.
  For Lemma 7 use the first case and see `lemma67_paper` for preservation.
* To construct the certificate follow V14/Rows.lean (Lemma 9), Game.lean
  and Formula.lean (Lemma 10), Iter.lean for Earlier, then Oracle.lean (9),
  Compile.lean (10)–(11) and Test.lean. A row and a family of rows fit in
  the two power sets above V_(2s−2), even when t = s−1. Depth.lean gives
  c_δ independently of θ. This proves the hypothesis used in Lemma 6.

## Two uses of the first successful stage

1. In V14/Preservation.lean (Lemma 7) the matrix ignores i. Choose θ to
   name the last new type of an odd depth d seen through t. From (5) the
   low queries are stable. The cut (6) makes the high queries final for
   the chosen witness. In Records.lean take δ from a finite halting record
   (7). Call a change of the existential bit from 1 to 0 an injury.
   Changes.lean shows that every injury forces a new type (8), proves
   convergence and converts the change bound to a nonadaptive reduction.
2. In V14/Main.lean the matrix uses i and has no oracle. It detects a
   prediction agreeing with the count through i. Fix δ, then q ≥ max(1,c_δ),
   then a recurrent depth-2q type θ. In Recurrence.lean (Proposition 11)
   the cut separates a later occurrence from every position through i,
   contradicting finality of that count. A decider for S would give a
   total predictor. At each fixed depth some type occurs infinitely often.

`Halt` is the jump of the empty oracle for the finite-prefix machine
convention. `theorem2_diagonal` also gives the result for ordinary halting.
The proof ends with Theorem 2. External consequences such as jump traceability
are outside this development.
-/
namespace V14Audit
open HFSplit V14Comparison Classical
noncomputable section

/-- The indices of the witnesses are exactly 1,...,k. -/
def positions (q n k : ℕ) := ∃ s : ℕ → ℕ,
  (∀ i, 1 ≤ i → i ≤ k → 0 < s i ∧ theory (2*q) (s i) = theory (2*q) n) ∧
  ∀ i j, 1 ≤ i → i < j → j ≤ k → theory (2*q+1) (s i) ≠ theory (2*q+1) (s j)

def paperSplit (x : ℕ) := positions (Q x) (N x) (K x)

theorem positions_iff (q n k) : positions q n k ↔ Witnesses q n k := by
  have eq {r a b} (ha : 0 < a) : theory r a = theory r b ↔ Same r a b :=
    (theory_eq ha).trans (typ_iff ha)
  constructor
  · rintro ⟨s,hs,hd⟩
    let f (i : Fin k) := s (i.val+1)
    have hf (i : Fin k) := hs (i.val+1) (by omega) i.isLt
    refine ⟨f,fun i => ⟨(hf i).1,(eq (hf i).1).mp (hf i).2⟩,?_⟩
    intro i j hne h
    have he := (eq (hf i).1).mpr h
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact hd _ _ (by omega) (Nat.succ_lt_succ hlt) j.isLt he
    · exact hd _ _ (by omega) (Nat.succ_lt_succ hgt) i.isLt he.symm
  · rintro ⟨f,hf,hd⟩
    let s (i : ℕ) := if h : i-1 < k then f ⟨i-1,h⟩ else 0
    have hs (i : ℕ) (h : i-1 < k) : s i = f ⟨i-1,h⟩ := dite_eq_left h
    refine ⟨s,?_,?_⟩
    · intro i hi hk
      rw [hs i (by omega)]
      exact ⟨(hf _).1,(eq (hf _).1).mpr (hf _).2⟩
    · intro i j hi hij hj
      rw [hs i (by omega),hs j (by omega)]
      intro he
      exact hd _ _ (by intro h;have := congrArg Fin.val h;simp only at this;omega)
        ((eq (hf _).1).mp he)

theorem paperSplit_iff (x) : paperSplit x ↔ Split x :=
  (positions_iff _ _ _).trans (split_iff x).symm

theorem positions_card {q n k} (hq : 0 < q) (hn : 0 < n) (hk : 0 < k) :
    positions q n k ↔ k ≤ (refSet q n).card := by
  rw [← split_card hq hn hk,split_iff]
  obtain ⟨h1,h2,h3⟩ := decode_query hq hn hk
  rw [h1,h2,h3,positions_iff]

/-- Example 3 in the indexing of Definition 1. The witnesses have
positions 2 and 3. See Example.lean for the two-move argument and chain. -/
theorem example3_positions : positions 1 2 2 :=
  (positions_iff 1 2 2).mpr ((split_query (by decide : 0 < 1)
    (by decide : 0 < 2) (by decide : 0 < 2)).mp Example.example3)

/-- Lemma 4. The bound counts distinct theories realized at positive
positions. The effective comparison uses their codes. No decision procedure
for whether an arbitrary code occurs anywhere is required. -/
theorem lemma4_theories (r) : ∃ T : Finset (Set (Form 0)),
    T.card ≤ tower (2*r^2) (r+1) ∧ ∀ S, S ∈ T ↔ ∃ i, 0 < i ∧ theory r i = S := by
  obtain ⟨h,hmem,_⟩ := lemma4_bound r
  refine ⟨(allTypes r).image (V14Comparison.realize r),Finset.card_image_le.trans h,?_⟩
  intro S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (Finset.mem_filter.mp hc).2
    exact ⟨_,hi,(realize_typ hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,hmem _ hi,realize_typ hi⟩

/- The final contradiction in §5. A decider would give a total correct
predictor. Take q at the uniform threshold returned by Proposition 11 and
then choose a recurrent class by the finite bound on depth-2q types. -/
open Nat.Partrec Nat.Partrec.Code in
theorem noncomputable_paper : ¬ ComputablePred Split := by
  intro h
  -- Search k = 1,2,… until the first no. Its predecessor is the count.
  obtain ⟨a,ha,ht⟩ := predictor h
  let g (p : ℕ × ℕ) := eval a (Encodable.encode p)
  have hg : Partrec g := eval_part.comp (Computable.const a) Primrec.encode.to_comp
  obtain ⟨c,hc⟩ := proposition11_paper hg (fun q n v hq hn hv =>
    (exact_iff q n v).mp (ha q n v hq hn hv))
  -- The threshold c depends on g alone, so this n need not be computed.
  obtain ⟨n,hn,hr⟩ := recurrent_exists (2*c)
  exact hc c le_rfl n hn ((recurrent_iff hn _).mp hr) (ht c n)

theorem paper_enumeration :
    PrimrecRel paperStage ∧ (∀ x, paperSplit x ↔ ∃ t, paperStage t x) :=
  ⟨stages.2.2.1,fun x => (paperSplit_iff x).trans (stages.2.2.2 x)⟩

/-- Enumerate by increasing t. Every finite collection of witnesses
is present by the maximum of its positions. -/
theorem paper_ce : REPred paperSplit := by
  apply (reExists (show PrimrecRel (fun x t => paperStage t x) from
    paper_enumeration.1.comp Primrec.snd Primrec.fst)).of_eq
  exact fun x => (paper_enumeration.2 x).symm

/-- Theorem 2. The split problem is c.e., of intermediate Turing degree,
and superlow. Both the strict upper bound and the truth table come from
the finite-graph proof of Proposition 8. Here Halt is Jump empty. -/
theorem theorem2_paper :
    REPred paperSplit ∧ degree empty < degree paperSplit ∧ degree paperSplit < degree Halt ∧
      TruthTable (Jump paperSplit) Halt := by
  -- Definition 1 and its enumeration use sets of sentences. Translate once
  -- to the implementation whose finite type codes are used in both bounds.
  have ce := paper_ce
  rw [show paperSplit = Split from funext fun x => propext (paperSplit_iff x)] at ce ⊢
  -- §3. A c.e. set reduces to Halt. Proposition 8 rules out the converse.
  obtain ⟨_,tt,incomplete⟩ := proposition8_paper
  have upper : degree Split < degree Halt := strict_iff.mp ⟨re_le_halt ce,incomplete⟩
  -- §5. A reduction to the empty oracle would yield a computable decider.
  have lower : degree empty < degree Split :=
    strict_iff.mp ⟨empty_le _,fun h => noncomputable_paper (le_empty h)⟩
  exact ⟨ce,lower,upper,tt⟩

/-- The same result with ordinary diagonal halting as the target.
Degree equality alone would not transport the truth-table conclusion.
Use the primitive recursive map on questions supplied by halt_to_diag. -/
theorem theorem2_diagonal :
    REPred paperSplit ∧ degree empty < degree paperSplit ∧ degree paperSplit < degree diag ∧
      TruthTable (Jump paperSplit) diag := by
  obtain ⟨h1,h2,h3,ht⟩ := theorem2_paper
  obtain ⟨f,hf,he⟩ := halt_to_diag
  exact ⟨h1,h2,diag_degree ▸ h3,tt_post ht hf he⟩

end
end V14Audit
