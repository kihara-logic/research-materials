import V15
import Lean

/- Follow type and proof references through all project libraries.
   Library dependencies outside the project cannot import this project. -/
open Lean in
run_cmd do
  let env ← getEnv
  let paper := #[
    `HFSplit.split_iff, `V14Audit.proposition11, `V14Audit.predictor,
    `V14Audit.matchStage, `V14Audit.prJ, `V14Audit.lemma6,
    `V14Audit.lemma7, `V14Audit.convergence, `V14Audit.injury_bound,
    `V14Audit.change_bound, `Paper.parity, `Paper.jumpMono,
    `Paper.strictJump, `HF14.graph, `HF14.numerical,
    `HF14.S.ack, `HF14.S.hf_re, `HF14.D.checks,
    `V14Audit.lemma9, `V14Audit.family_iff, `HFSplit.FO.plays_iff,
    `HFSplit.FO.match14_iff, `HFSplit.FO.select14_iff, `HFSplit.FO.iter14_iff,
    `V14Audit.Library.compiled, `V14Audit.Library.inspect1, `V14Audit.Library.inspect2,
    `V14Audit.positions_iff, `V14Audit.paperSplit_iff, `V14Audit.paper_enumeration,
    `V14Audit.stages, `V14Audit.stageRef_card, `HFSplit.types_restrict,
    `HFSplit.Form.describe, `HFSplit.FO.ordinal_iff, `V14Audit.guard_formula,
    `V14Audit.lower_spec, `V14Audit.Library.wrap_spec, `V14Audit.Good.responses,
    `DepthComparison.certificate, `DepthComparison.boundary, `DepthComparison.uniform_constants,
    `V14Comparison.proposition8_paper, `V14Comparison.equation7_paper, `V14Comparison.same_constant,
    `V14Comparison.records_matrix, `V14Comparison.graph_iff, `V14Comparison.onGraph_re,
    `V14Comparison.record_iff, `V14Comparison.checks_sparse, `V14Comparison.erase_free,
    `HF14.sigma1_HF, `V14Comparison.high_final, `V14Audit.eq8,
    `V14Audit.eventual_agreement, `Paper.affirmative_eq, `V14Audit.noncomputable_paper,
    `V14Audit.proposition11_partial, `V14Comparison.proposition11_paper, `V14Audit.matchStage_all,
    `V14Comparison.exact_iff, `V14Comparison.split_card, `V14Comparison.recurrent_iff,
    `V14Comparison.refSet_card, `V14Comparison.theory_eq,
    `V14Audit.paper_ce, `V14Audit.observe_spec, `V14Audit.observingSentence,
    `V14Audit.observingDepth, `V14Audit.delay_iff, `V14Audit.firstHitSeparates, `V14Audit.agreementFromCut,
    `Lemma67.lastBy, `Lemma67.windowAnswer, `HFSplit.low,
    `V14Comparison.recordConjuncts, `V14Audit.eventuallyWorks, `V14Audit.lateHitSound,
    `V14Audit.truthTableOfChanges, `V14Audit.agreementAfterLast, `V14Audit.agreementIsFinal,
    `V14Audit.laterRefinement, `HFSplit.FO.D.match14, `HFSplit.FO.D.yes14, `HFSplit.FO.D.atom14,
    `V14Audit.Library.stageTest, `V14Audit.Library.stageTest_spec, `V14Audit.Library.insertGuard_sat,
    `DepthComparison.stageTest_depth, `DepthComparison.insertGuard_depth]
  let legacy := #[
    `HFSplit.split_iff, `V14Audit.theorem2, `V14Audit.proposition8,
    `V14Audit.proposition11, `V14Audit.predictor, `V14Audit.matchStage,
    `V14Audit.prJ, `V14Audit.lemma6, `V14Audit.lemma7,
    `V14Audit.convergence, `V14Audit.injury_bound, `V14Audit.change_bound,
    `Paper.parity, `Paper.jumpMono, `Paper.strictJump,
    `HF14.graph, `HF14.numerical, `HF14.S.ack,
    `HF14.S.hf_re, `HF14.runs_re, `HF14.D.checks,
    `HF14.equation7, `V14Audit.lemma9, `V14Audit.family_iff,
    `HFSplit.FO.plays_iff, `HFSplit.FO.match14_iff, `HFSplit.FO.select14_iff,
    `HFSplit.FO.iter14_iff, `V14Audit.Library.compiled, `V14Audit.Library.inspect1,
    `V14Audit.Library.inspect2]
  let records := #[`V14Comparison.records_matrix, `V14Comparison.recordConjuncts,
    `V14Comparison.same_constant, `V14Audit.injury_bound, `V14Audit.convergence,
    `V14Audit.truthTableOfChanges]
  let complexity := #[`NK.proposition13, `NK.lemma12, `NK.smallWidth, `NK.recover,
    `NK.decodeCost, `NK.transform, `NK.fits, `NK.read_correct, `NK.factor, `NK.index_det,
    `NK.lower, `NK.distinguish, `NK.recurrent_first, `NK.sameZ, `NK.psi_iff,
    `NK.depthPsi, `NK.laterOrd, `NK.bitSat, `NK.graph_exists, `NK.unbounded,
    `NK.prLast, `NK.raw_free, `NK.raw_mono, `NK.limit, `NK.prRaw,
    `HFSplit.Form.sat_rel, `HFSplit.Form.sat_scott, `HF14.S.ack, `HF14.Num.pr2]
  for (root,expected) in #[(
      `V14Comparison.sparse_approximation_halt,records),(`V14Audit.theorem2_sentences,legacy),(`V14Audit.theorem2_paper,paper),
      (`NK.proposition13,complexity),
      (`V15.theorem2,paper ++ complexity ++ #[`NK.excess, `NK.optimal, `NK.nonKTrivial])] do
    IO.println s!"Root {root}"
    let mut pending := #[root]
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      unless (`HFSplit).isPrefixOf m || (`Paper).isPrefixOf m || (`V14).isPrefixOf m || (`V15).isPrefixOf m || (`NonKTrivial).isPrefixOf m do continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing declaration {n}"
      for u in ci.getUsedConstantsAsSet do
        unless seen.contains u do pending := pending.push u
    if root == `NK.proposition13 then
      for n in #[`V14Audit.lemma7, `V14Comparison.proposition8_paper, `V14Comparison.proposition11_paper,
          `V14Audit.theorem2_paper] do
        if seen.contains n then throwError "Unexpected dependency on {n}"
    for n in expected do
      unless seen.contains n do throwError "Missing proof step {n} for {root}"
      IO.println s!"Uses {n}"
    IO.println s!"PASS: {root} visited {seen.toList.length} local declarations and uses {expected.size} required steps."
