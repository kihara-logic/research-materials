import V14

open HFSplit V14Audit
example : REPred Split ∧ Strict empty Split ∧ Strict Split Halt ∧ TruthTable (Jump Split) Halt :=
  theorem2
example : REPred refinement ∧ degree empty < degree refinement ∧ degree refinement < degree Halt ∧
    TruthTable (Jump refinement) Halt := theorem2_sentences
#check split_query
#check theorem2
#check theorem2_mathlib
#check theorem2_sentences
#check Example.example3
#check lemma4_bound
#check lemma4_arbitrary
#check prAgreement
#check lemma5
#check lemma6_total
#check lemma7_total
#check HF14.numerical
#check HF14.convert_iff
#check HF14.sigma1_HF
#check HF14.runs_re
#check HF14.equation7
#check event_iff
#check event2_iff
#check prJ
#check prJ2
#check approximation
#check proposition8
#check lemma9
#check lemma10_formula
#check proposition11_partial
#print axioms theorem2
#print axioms theorem2_mathlib
#print axioms theorem2_sentences
#print axioms Example.example3
#print axioms lemma4_arbitrary
#print axioms lemma6_total
#print axioms lemma7_total
#print axioms HF14.equation7
#print axioms approximation
#print axioms proposition8
#print axioms lemma9
#print axioms lemma10_formula
#print axioms proposition11_partial

-- All declarations first proved in the two comparison files are public.
#check V14Comparison.theory
#check V14Comparison.theory_eq
#print axioms V14Comparison.theory_eq
#check V14Comparison.realize
#check V14Comparison.realize_typ
#print axioms V14Comparison.realize_typ
#check V14Comparison.finalCodes
#check V14Comparison.mem_final
#print axioms V14Comparison.mem_final
#check V14Comparison.eventually_final
#print axioms V14Comparison.eventually_final
#check V14Comparison.refSet
#check V14Comparison.refSet_spec
#print axioms V14Comparison.refSet_spec
#check V14Comparison.refSet_card
#print axioms V14Comparison.refSet_card
#check V14Comparison.exact_iff
#print axioms V14Comparison.exact_iff
#check V14Comparison.split_card
#print axioms V14Comparison.split_card
#check V14Comparison.recurrent_iff
#print axioms V14Comparison.recurrent_iff
#check V14Comparison.proposition11_paper
#print axioms V14Comparison.proposition11_paper
#check V14Comparison.high_final
#print axioms V14Comparison.high_final
#check V14Comparison.same_constant
#print axioms V14Comparison.same_constant
#check V14Comparison.unused_slot
#print axioms V14Comparison.unused_slot
#check V14Comparison.freeOfOracle
#check V14Comparison.erase_free
#print axioms V14Comparison.erase_free
#check V14Comparison.separated_equation7
#print axioms V14Comparison.separated_equation7
#check V14Comparison.off_pattern
#print axioms V14Comparison.off_pattern
#check V14Comparison.diag
#check V14Comparison.diag_re
#print axioms V14Comparison.diag_re
#check V14Comparison.halt_to_diag
#print axioms V14Comparison.halt_to_diag
#check V14Comparison.tt_post
#print axioms V14Comparison.tt_post
#check V14Comparison.tt_diag
#print axioms V14Comparison.tt_diag
#check V14Comparison.diag_degree
#print axioms V14Comparison.diag_degree
#check V14Comparison.alternate_theorem2
#print axioms V14Comparison.alternate_theorem2
#check V14Comparison.cell
#check V14Comparison.wellFormed
#check V14Comparison.agrees
#check V14Comparison.checks_sparse
#print axioms V14Comparison.checks_sparse
#check V14Comparison.fromRecords
#check V14Comparison.records_matrix
#print axioms V14Comparison.records_matrix
#check V14Comparison.sparse_approximation
#print axioms V14Comparison.sparse_approximation
#check DepthComparison.cost
#check DepthComparison.constantFor
#check DepthComparison.ren_depth
#print axioms DepthComparison.ren_depth
#check DepthComparison.compile_depth
#print axioms DepthComparison.compile_depth
#check DepthComparison.all_depth
#print axioms DepthComparison.all_depth
#check DepthComparison.verify_depth
#print axioms DepthComparison.verify_depth
#check DepthComparison.close_depth
#print axioms DepthComparison.close_depth
#check DepthComparison.wrap_depth
#print axioms DepthComparison.wrap_depth
#check DepthComparison.c1_depth
#print axioms DepthComparison.c1_depth
#check DepthComparison.c2_depth
#print axioms DepthComparison.c2_depth
#check DepthComparison.uniform_constants
#print axioms DepthComparison.uniform_constants
#check DepthComparison.checkFormula
#check DepthComparison.certificate
#print axioms DepthComparison.certificate
#check DepthComparison.early_sound
#print axioms DepthComparison.early_sound
#check DepthComparison.boundary
#print axioms DepthComparison.boundary

-- Explicit constructions, quantifier depths and intermediate steps.
#check V14Audit.example3_positions
#print axioms V14Audit.example3_positions
#check V14Audit.lemma4_theories
#print axioms V14Audit.lemma4_theories
#check V14Audit.paper_ce
#print axioms V14Audit.paper_ce
#check V14Audit.observingSentence
#print axioms V14Audit.observingSentence
#check V14Audit.observingDepth
#print axioms V14Audit.observingDepth
#check V14Audit.observe_spec
#print axioms V14Audit.observe_spec
#check V14Audit.indexedWitnessAt_iff
#print axioms V14Audit.indexedWitnessAt_iff
#check V14Audit.lemma6_paper
#print axioms V14Audit.lemma6_paper
#check V14Audit.Library.insertGuard_sat
#print axioms V14Audit.Library.insertGuard_sat
#check V14Audit.Library.stageTest
#print axioms V14Audit.Library.stageTest
#check V14Audit.Library.stageTest_sat
#print axioms V14Audit.Library.stageTest_sat
#check V14Audit.Library.stageTest_spec
#print axioms V14Audit.Library.stageTest_spec
#check DepthComparison.close_startsWithEx
#print axioms DepthComparison.close_startsWithEx
#check DepthComparison.insertGuard_depth
#print axioms DepthComparison.insertGuard_depth
#check DepthComparison.stageTest_depth
#print axioms DepthComparison.stageTest_depth
#check V14Audit.delay_iff
#print axioms V14Audit.delay_iff
#check V14Audit.firstHitSeparates
#print axioms V14Audit.firstHitSeparates
#check V14Audit.agreementFromCut
#print axioms V14Audit.agreementFromCut
#check V14Comparison.recordConjuncts
#print axioms V14Comparison.recordConjuncts
#check V14Audit.eventuallyWorks
#print axioms V14Audit.eventuallyWorks
#check V14Audit.lateHitSound
#print axioms V14Audit.lateHitSound
#check V14Audit.truthTableOfChanges
#print axioms V14Audit.truthTableOfChanges
#check V14Audit.agreementAfterLast
#print axioms V14Audit.agreementAfterLast
#check V14Audit.agreementIsFinal
#print axioms V14Audit.agreementIsFinal
#check V14Audit.laterRefinement
#print axioms V14Audit.laterRefinement

-- Revised statements and certificates used by the paper-facing proof.
example : REPred paperSplit ∧ degree empty < degree paperSplit ∧ degree paperSplit < degree Halt ∧
    TruthTable (Jump paperSplit) Halt := theorem2_paper

#check Form.extensions_nodup
#print axioms Form.extensions_nodup
#check Form.sat_scott
#print axioms Form.sat_scott
#check types_restrict
#print axioms types_restrict
#check FO.ordinal_iff
#print axioms FO.ordinal_iff
#check Good.responses
#print axioms Good.responses
#check lower_spec
#print axioms lower_spec
#check guard_formula
#print axioms guard_formula
#check eventual_agreement
#print axioms eventual_agreement
#check eq8
#print axioms eq8
#check Paper.affirmative_eq
#print axioms Paper.affirmative_eq
#check matchStage_all
#print axioms matchStage_all
#check V14Comparison.graph_iff
#print axioms V14Comparison.graph_iff
#check V14Comparison.onGraph_re
#print axioms V14Comparison.onGraph_re
#check V14Comparison.record_iff
#print axioms V14Comparison.record_iff
#check V14Comparison.equation7_paper
#print axioms V14Comparison.equation7_paper
#check V14Comparison.sparse_approximation_halt
#print axioms V14Comparison.sparse_approximation_halt
#check V14Comparison.proposition8_paper
#print axioms V14Comparison.proposition8_paper
#check mem_stageTypes
#print axioms mem_stageTypes
#check mem_stageRef
#print axioms mem_stageRef
#check stageRef_card
#print axioms stageRef_card
#check stageTypes_eq
#print axioms stageTypes_eq
#check restriction_onto
#print axioms restriction_onto
#check paperStage_iff
#print axioms paperStage_iff
#check stages
#print axioms stages
#check lemma5_paper
#print axioms lemma5_paper
#check high_paper
#print axioms high_paper
#check witnessAt_iff
#print axioms witnessAt_iff
#check lemma67_paper
#print axioms lemma67_paper
#check equation8_paper
#print axioms equation8_paper
#check positions_iff
#print axioms positions_iff
#check positions_card
#print axioms positions_card
#check paperSplit_iff
#print axioms paperSplit_iff
#check paper_enumeration
#print axioms paper_enumeration
#check noncomputable_paper
#print axioms noncomputable_paper
#check theorem2_diagonal
#print axioms theorem2_diagonal
#check theorem2_paper
#print axioms theorem2_paper
