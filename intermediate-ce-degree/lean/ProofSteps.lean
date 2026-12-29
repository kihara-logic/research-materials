import V15
import Lean

/- Check direct references in actual proof terms. A statement carrying a
   hypothesis, a module import or a mention in a comment does not suffice.
   The first five groups follow the definitions, Lemmas 6–7, Proposition 8,
   the construction in §4, and the lower bound. Include the sentence-level
   corollaries even where the main argument computes with type codes. -/
open Lean in
run_cmd do
  let env ← getEnv
  let steps : Array (Name × Array Name) := #[
    -- Section 6 and the final conjunction
    (`V15.theorem2, #[`V14Audit.theorem2_paper, `V15.proposition13, `NK.optimal]),
    (`V15.proposition13, #[`V15.split_eq, `NK.proposition13, `NK.nonKTrivial]),
    (`V15.lemma12, #[`NK.lemma12, `V14Comparison.theory_eq]),
    (`V15.number_spec, #[`NK.lower, `V15.stage_count, `NK.fixed]),
    (`NK.optimal, #[`NK.indexed, `NK.safe, `NK.header_len]),
    (`NK.clockOptimal, #[`NK.realize, `NK.optimal]),
    (`NK.proposition13, #[`NK.lemma12, `NK.smallWidth, `NK.decodeCost, `NK.recurrent_first, `NK.recover]),
    (`NK.nonKTrivial, #[`NK.excess, `NK.proposition13]),
    (`NK.excess, #[`NK.growth, `NK.lower]),
    (`NK.recover, #[`NK.read_correct, `V14Comparison.eventually_final, `HFSplit.mem_refs]),
    (`NK.decodeCost, #[`NK.transform, `NK.prTicket, `NK.uniqueTicket]),
    (`NK.smallWidth, #[`NK.describe, `NK.lower, `NK.index_det]),
    (`NK.read_correct, #[`NK.fits, `NK.answer_initial, `V14Comparison.split_card]),
    (`NK.lemma12, #[`NK.graph_exists, `NK.limit, `NK.sameZ, `NK.unbounded, `NK.prLast]),
    (`NK.sameZ, #[`NK.psi_iff, `NK.index_at, `NK.depthPsi, `NK.word_ext]),
    (`NK.psi_iff, #[`HFSplit.Form.sat_rel, `HFSplit.Form.sat_scott, `NK.bitSat, `NK.fresh_inj]),
    (`NK.coreSat, #[`NK.nowSat, `NK.laterOrd, `NK.column_bit]),
    (`NK.graph_exists, #[`NK.output, `HF14.S.en]),
    (`NK.limit, #[`NK.raw_free, `NK.raw_mono]),
    (`V14Audit.theorem2_paper, #[
      `V14Audit.paper_ce, `V14Audit.paperSplit_iff, `V14Comparison.proposition8_paper, `V14Audit.noncomputable_paper]),
    (`V14Audit.paper_ce, #[
      `V14Audit.paper_enumeration]),
    (`V14Audit.paper_enumeration, #[
      `V14Audit.stages]),
    (`V14Audit.paperSplit_iff, #[
      `V14Audit.positions_iff, `HFSplit.split_iff]),
    (`V14Audit.positions_iff, #[
      `V14Comparison.theory_eq, `HFSplit.typ_iff]),
    (`V14Audit.example3_positions, #[
      `V14Audit.Example.example3]),
    (`V14Audit.lemma4_theories, #[
      `V14Audit.lemma4_bound]),
    (`V14Audit.lemma5_paper, #[
      `HFSplit.low]),
    (`HFSplit.low, #[
      `HFSplit.types_restrict]),

    (`V14Audit.lemma6_paper, #[
      `V14Audit.library, `V14Audit.Library.inspect1, `V14Audit.Library.inspect2, `V14Audit.observe_spec, `V14Audit.witnessAt_iff, `V14Audit.indexedWitnessAt_iff]),
    (`V14Audit.lemma6, #[
      `V14Audit.observe_spec, `V14Audit.observingSentence]),
    (`V14Audit.observe_spec, #[
      `DepthComparison.certificate, `V14Audit.observingDepth, `HFSplit.Form.sat_rel]),
    (`V14Audit.observingDepth, #[
      `HFSplit.Form.depth_rel]),
    (`V14Audit.Library.lemma6a, #[
      `V14Audit.fromInspection, `V14Audit.Library.inspect1]),
    (`V14Audit.fromInspection, #[
      `V14Audit.lemma6]),
    (`V14Audit.Library.lemma6b, #[
      `V14Audit.lemma6, `V14Audit.Library.inspect2]),
    (`V14Audit.lemma7, #[
      `Lemma67.lastBy, `V14Audit.firstHitSeparates, `V14Audit.agreementFromCut]),
    (`V14Audit.firstHitSeparates, #[
      `HFSplit.Form.sat_scott, `V14Audit.delay_iff, `DepthComparison.boundary, `HFSplit.typ_iff]),
    (`V14Audit.agreementFromCut, #[
      `Lemma67.windowAnswer]),
    (`Lemma67.windowAnswer, #[
      `HFSplit.low, `V14Comparison.high_final]),

    (`V14Comparison.proposition8_paper, #[
      `V14Comparison.equation7_paper, `V14Comparison.same_constant, `V14Audit.prJ, `V14Audit.injury_bound, `V14Audit.convergence, `V14Audit.change_bound, `V14Audit.truthTableOfChanges, `Paper.below]),
    (`V14Comparison.equation7_paper, #[
      `V14Comparison.records_matrix, `V14Comparison.onGraph_re, `V14Comparison.record_iff]),
    (`V14Comparison.records_matrix, #[
      `V14Comparison.recordConjuncts]),
    (`V14Comparison.recordConjuncts, #[
      `HF14.sigma1_HF, `HF14.D.checks, `V14Comparison.checks_sparse]),
    (`V14Comparison.same_constant, #[
      `V14Audit.library, `V14Audit.Library.lemma6a, `V14Audit.lemma7]),
    (`V14Audit.injury_bound, #[
      `V14Audit.eq8, `HFSplit.types_bound]),
    (`V14Audit.eq8, #[
      `V14Audit.lemma7, `Paper.least_odd]),
    (`V14Audit.convergence, #[
      `V14Audit.eventuallyWorks, `V14Audit.lateHitSound, `HFSplit.stabilize]),
    (`V14Audit.eventuallyWorks, #[
      `V14Audit.fixed]),
    (`V14Audit.lateHitSound, #[
      `V14Audit.lemma7, `V14Audit.eventual_agreement]),
    (`V14Audit.change_bound, #[
      `V14Audit.injury_bound, `V14Audit.changes]),
    (`V14Audit.truthTableOfChanges, #[
      `Paper.parity, `V14Audit.changes, `Paper.final_count]),
    (`Paper.parity, #[
      `Paper.affirmative_eq]),
    (`Paper.below, #[
      `Paper.strictJump, `Paper.jumpMono, `Paper.tt_le]),

    (`V14Audit.library, #[
      `V14Audit.guard_formula, `V14Audit.small_formula, `V14Audit.ask_formula]),
    (`V14Audit.ask_formula, #[
      `HFSplit.FO.D.atom14]),
    (`HFSplit.FO.D.atom14, #[
      `HFSplit.FO.D.yes14]),
    (`HFSplit.FO.D.yes14, #[
      `HFSplit.FO.D.selection14, `HFSplit.FO.select14_iff]),
    (`HFSplit.FO.D.selection14, #[
      `HFSplit.FO.D.match14]),
    (`HFSplit.FO.select14_iff, #[
      `HFSplit.FO.match14_iff, `V14Audit.lemma9]),
    (`HFSplit.FO.match14_iff, #[
      `HFSplit.FO.plays_iff, `V14Audit.family_iff, `HFSplit.FO.encodeMoves]),
    (`HFSplit.FO.encodeMoves, #[
      `V14Audit.lemma9]),
    (`V14Audit.lemma10_formula, #[
      `HFSplit.FO.D.match14, `HFSplit.FO.match14_iff, `HFSplit.typ_iff]),
    (`V14Audit.Library.inspect1, #[
      `V14Audit.Library.stageTest_spec, `V14Audit.Library.wrap_spec, `V14Audit.Library.verified]),
    (`V14Audit.Library.inspect2, #[
      `V14Audit.Library.stageTest_spec, `V14Audit.Library.wrap_spec, `V14Audit.Library.verified]),
    (`V14Audit.Library.stageTest_spec, #[
      `V14Audit.Library.stageTest_sat]),
    (`V14Audit.Library.stageTest_sat, #[
      `V14Audit.Library.insertGuard_sat]),
    (`V14Audit.Library.verified, #[
      `V14Audit.Library.compiled]),
    (`DepthComparison.c1_depth, #[
      `DepthComparison.stageTest_depth, `DepthComparison.verify_depth]),
    (`DepthComparison.c2_depth, #[
      `DepthComparison.stageTest_depth, `DepthComparison.verify_depth]),
    (`DepthComparison.uniform_constants, #[
      `DepthComparison.c1_depth, `DepthComparison.c2_depth]),

    (`V14Audit.noncomputable_paper, #[
      `V14Audit.predictor, `V14Comparison.proposition11_paper, `HFSplit.recurrent_exists]),
    (`V14Comparison.proposition11_paper, #[
      `V14Audit.proposition11_partial, `V14Comparison.exact_iff, `V14Comparison.recurrent_iff]),
    (`V14Audit.proposition11_partial, #[
      `V14Audit.proposition11]),
    (`V14Audit.proposition11, #[
      `DepthComparison.uniform_constants, `V14Audit.matchStage, `V14Audit.proposition11_of_detection]),
    (`V14Audit.matchStage, #[
      `V14Audit.matchStage_all]),
    (`V14Audit.matchStage_all, #[
      `HF14.numerical, `HFSplit.match_re]),
    (`V14Audit.proposition11_of_detection, #[
      `V14Audit.agreementAfterLast, `DepthComparison.boundary, `V14Audit.agreementIsFinal, `V14Audit.laterRefinement]),
    (`V14Audit.laterRefinement, #[
      `HFSplit.typ_iff, `V14Comparison.mem_final]),
    (`V14Audit.theorem2_diagonal, #[
      `V14Audit.theorem2_paper, `V14Comparison.halt_to_diag, `V14Comparison.tt_post])]
  let mut checked := 0
  for (n, wanted) in steps do
    let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
    let deps := thm.value.getUsedConstants
    for m in wanted do
      unless deps.contains m do
        throwError "Missing direct proof reference {n} → {m}"
      IO.println s!"{n} → {m}"
      checked := checked + 1
  IO.println s!"PASS: {checked} direct proof references in {steps.size} theorems."
