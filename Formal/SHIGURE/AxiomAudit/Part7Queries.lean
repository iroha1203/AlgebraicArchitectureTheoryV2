import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelPortPullback
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueries
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueryExamples
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueryImage
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueryImageExamples
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelQueryWords
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelRootSelection
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelSharpness
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelShiftRegister

/-! # Kernel audit for sharpness, finite public queries and root observations (Example 23.11 and Corollary 20.17) -/

namespace SHIGURE.AxiomAudit.Part7Queries

open MinimalScheme.RankOneHankel MinimalScheme.QueryPath MinimalScheme.QueryPath.IntegerTest

/-- Changing the basis preserves the answers, changing the operation can change them. -/
theorem check_answers :
    answers signed = answers fixed ∧ answers fixed ≠ answers killed :=
  answers_test

#shigure_assert_standard_axioms_of [
  SHIGURE.MinimalScheme.pullbackPortMap,
  SHIGURE.MinimalScheme.portMatrix_pullback,
  SHIGURE.MinimalScheme.portMatrix_pullbackLE,
  SHIGURE.MinimalScheme.QueryPath.Index,
  SHIGURE.MinimalScheme.QueryPath.word_length,
  SHIGURE.MinimalScheme.QueryPath.queries,
  SHIGURE.MinimalScheme.QueryPath.responses,
  SHIGURE.MinimalScheme.QueryPath.coordinates,
  SHIGURE.MinimalScheme.QueryPath.assemble,
  SHIGURE.MinimalScheme.QueryPath.finite_index,
  SHIGURE.MinimalScheme.QueryPath.responses_apply,
  SHIGURE.MinimalScheme.QueryPath.responses_map,
  SHIGURE.MinimalScheme.QueryPath.responses_pullback,
  SHIGURE.MinimalScheme.QueryPath.portMatrix_global,
  SHIGURE.MinimalScheme.QueryPath.assemble_coordinates,
  SHIGURE.MinimalScheme.QueryPath.coordinates_assemble,
  SHIGURE.MinimalScheme.QueryPath.coordinateEquiv,
  SHIGURE.MinimalScheme.QueryPath.coordinates_pullback,
  SHIGURE.MinimalScheme.QueryPath.assemble_pullback,
  SHIGURE.MinimalScheme.QueryPath.responses_table,
  SHIGURE.MinimalScheme.QueryPath.responses_eq_iff,
  SHIGURE.MinimalScheme.QueryPath.unique_iso_iff_responses,
  SHIGURE.MinimalScheme.QueryPath.KilledFamily,
  SHIGURE.MinimalScheme.QueryPath.integer_image_test,
  SHIGURE.MinimalScheme.QueryPath.complementary_outside,
  SHIGURE.MinimalScheme.QueryPath.sharp_queries,
  SHIGURE.MinimalScheme.QueryPath.Answers,
  SHIGURE.MinimalScheme.QueryPath.observation,
  SHIGURE.MinimalScheme.QueryPath.answers,
  SHIGURE.MinimalScheme.QueryPath.restore,
  SHIGURE.MinimalScheme.QueryPath.answers_table,
  SHIGURE.MinimalScheme.QueryPath.answers_pullback,
  SHIGURE.MinimalScheme.QueryPath.answers_restore,
  SHIGURE.MinimalScheme.QueryPath.mem_image_iff,
  SHIGURE.MinimalScheme.QueryPath.exact_image_iff,
  SHIGURE.MinimalScheme.QueryPath.unique_iso_iff_answers,
  SHIGURE.MinimalScheme.QueryPath.mem_image_iff_charts,
  SHIGURE.MinimalScheme.QueryPath.restore_from_charts,
  SHIGURE.MinimalScheme.QueryPath.image_pullback,
  SHIGURE.MinimalScheme.QueryPath.restore_pullback,
  SHIGURE.MinimalScheme.QueryPath.image_mapScalars_iff,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.onePort,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.state,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.state_test,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.answers_test,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.observation_test,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.zeroModel,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.image_test,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.tableOf,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.certificate_test,
  SHIGURE.MinimalScheme.QueryPath.IntegerTest.restoration_test,
  SHIGURE.MinimalScheme.QueryPath.signature,
  SHIGURE.MinimalScheme.QueryPath.model,
  SHIGURE.MinimalScheme.QueryPath.modelMap,
  SHIGURE.MinimalScheme.QueryPath.family,
  SHIGURE.MinimalScheme.QueryPath.word,
  SHIGURE.MinimalScheme.QueryPath.evaluates,
  SHIGURE.MinimalScheme.QueryPath.inputState,
  SHIGURE.MinimalScheme.QueryPath.output,
  SHIGURE.MinimalScheme.QueryPath.output_comm,
  SHIGURE.MinimalScheme.QueryPath.reading,
  SHIGURE.MinimalScheme.QueryPath.reading_eq,
  SHIGURE.MinimalScheme.QueryPath.integer_query_test,
  SHIGURE.Diagnostic.RootQuery.cellSupport,
  SHIGURE.Diagnostic.RootQuery.squareRootOperator,
  SHIGURE.Diagnostic.RootQuery.squareRoot_charpoly,
  SHIGURE.Diagnostic.RootQuery.squareRoot_spectrum,
  SHIGURE.Diagnostic.RootQuery.radical_global,
  SHIGURE.Diagnostic.RootQuery.radical_fiber,
  SHIGURE.Diagnostic.RootQuery.radicalEigenvalues,
  SHIGURE.Diagnostic.RootQuery.radical_fixed,
  SHIGURE.Diagnostic.RootQuery.descended_and_selection,
  SHIGURE.MinimalScheme.ShiftRegister.noLaws,
  SHIGURE.MinimalScheme.ShiftRegister.total_rank,
  SHIGURE.MinimalScheme.ShiftRegister.system_ranks,
  SHIGURE.MinimalScheme.ShiftRegister.basisColumn,
  SHIGURE.MinimalScheme.ShiftRegister.basisRow,
  SHIGURE.MinimalScheme.ShiftRegister.reach_column,
  SHIGURE.MinimalScheme.ShiftRegister.reach_epi,
  SHIGURE.MinimalScheme.ShiftRegister.observe_row,
  SHIGURE.MinimalScheme.ShiftRegister.observation_split,
  SHIGURE.MinimalScheme.ShiftRegister.system_minimal,
  SHIGURE.MinimalScheme.ShiftRegister.realization,
  SHIGURE.MinimalScheme.ShiftRegister.line_ne_zero,
  SHIGURE.MinimalScheme.ShiftRegister.not_isomorphic,
  SHIGURE.MinimalScheme.ShiftRegister.sharpness,
  SHIGURE.MinimalScheme.ShiftRegister.Point,
  SHIGURE.MinimalScheme.ShiftRegister.Loop,
  SHIGURE.MinimalScheme.ShiftRegister.ports,
  SHIGURE.MinimalScheme.ShiftRegister.ranks,
  SHIGURE.MinimalScheme.ShiftRegister.iterate,
  SHIGURE.MinimalScheme.ShiftRegister.iterate_length,
  SHIGURE.MinimalScheme.ShiftRegister.insert,
  SHIGURE.MinimalScheme.ShiftRegister.columns,
  SHIGURE.MinimalScheme.ShiftRegister.insert_columns,
  SHIGURE.MinimalScheme.ShiftRegister.insert_ext,
  SHIGURE.MinimalScheme.ShiftRegister.read,
  SHIGURE.MinimalScheme.ShiftRegister.insert_read,
  SHIGURE.MinimalScheme.ShiftRegister.advance,
  SHIGURE.MinimalScheme.ShiftRegister.insert_advance,
  SHIGURE.MinimalScheme.ShiftRegister.system,
  SHIGURE.MinimalScheme.ShiftRegister.line_empty,
  SHIGURE.MinimalScheme.ShiftRegister.line_first,
  SHIGURE.MinimalScheme.ShiftRegister.reach_short,
  SHIGURE.MinimalScheme.ShiftRegister.reach_long,
  SHIGURE.MinimalScheme.ShiftRegister.public_short,
  SHIGURE.MinimalScheme.ShiftRegister.public_last,
  SHIGURE.MinimalScheme.ShiftRegister.observe_short
]

end SHIGURE.AxiomAudit.Part7Queries

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Queries
