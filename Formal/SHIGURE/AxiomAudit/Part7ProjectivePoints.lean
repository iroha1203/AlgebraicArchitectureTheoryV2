import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveAffineSections
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveAssignments
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveGraphWitnesses
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveSheafGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveSpectrumTests
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveSummandPoints
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTensorGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTestNaturality
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTestSections
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTestSplitting
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTestUnit

/-! # Kernel audit for tensor points of finite projective modules and natural graph tables (Theorem 22.2a) -/

namespace SHIGURE.AxiomAudit.Part7ProjectivePoints

open Reconstruction.ProjectiveTests Reconstruction.ProjectiveTests.LinearWitnesses

/-- A natural constant family with nonzero value cannot be a linear comparison. -/
theorem check_linear :
    (∃ G : LinearGraph M M, G.graph.app ℤ 0 = 0) ∧
    ¬ ∃ G : LinearGraph M M, G.graph = constantGraph generator :=
  linear_graph_test

#shigure_assert_standard_axioms_of [
  SHIGURE.Reconstruction.ProjectiveTests.tensorCarrier,
  SHIGURE.Reconstruction.ProjectiveTests.affineIso,
  SHIGURE.Reconstruction.ProjectiveTests.affineIso_testSection,
  SHIGURE.Reconstruction.ProjectiveTests.affineIso_tmul,
  SHIGURE.Reconstruction.ProjectiveTests.affineIso_sectionMap,
  SHIGURE.Reconstruction.ProjectiveTests.affineIso_point,
  SHIGURE.Reconstruction.ProjectiveTests.affineIso_map,
  SHIGURE.Reconstruction.ProjectiveTests.rightPoints,
  SHIGURE.Reconstruction.ProjectiveTests.rightPoints_natural,
  SHIGURE.Reconstruction.ProjectiveTests.rightPoints_tmul,
  SHIGURE.Reconstruction.ProjectiveTests.Arguments,
  SHIGURE.Reconstruction.ProjectiveTests.pushArguments,
  SHIGURE.Reconstruction.ProjectiveTests.slotsEquiv,
  SHIGURE.Reconstruction.ProjectiveTests.inputModule,
  SHIGURE.Reconstruction.ProjectiveTests.pointInputs,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumInputs,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumInputs_apply,
  SHIGURE.Reconstruction.ProjectiveTests.encode_over,
  SHIGURE.Reconstruction.ProjectiveTests.pointInputs_pullback,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumInputs_natural,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumInputs_global,
  SHIGURE.Reconstruction.ProjectiveTests.pointInputs_map,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumPoints_map,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumInputs_map,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.integral,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.M,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.generator,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.generator_ne_zero,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.Fiber,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.entry,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.entry_zero,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.push_entry,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.tensor_ne_zero,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.constantGraph,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.constantGraph_apply,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.graph_test,
  SHIGURE.Reconstruction.ProjectiveTests.LinearWitnesses.linear_graph_test,
  SHIGURE.Reconstruction.ProjectiveTests.toSheaf,
  SHIGURE.Reconstruction.ProjectiveTests.toSheaf_app,
  SHIGURE.Reconstruction.ProjectiveTests.toTensor,
  SHIGURE.Reconstruction.ProjectiveTests.toTensor_app,
  SHIGURE.Reconstruction.ProjectiveTests.toTensor_toSheaf,
  SHIGURE.Reconstruction.ProjectiveTests.toSheaf_toTensor,
  SHIGURE.Reconstruction.ProjectiveTests.graphEquiv,
  SHIGURE.Reconstruction.ProjectiveTests.toSheaf_linear,
  SHIGURE.Reconstruction.ProjectiveTests.toSheaf_comp,
  SHIGURE.Reconstruction.ProjectiveTests.affine,
  SHIGURE.Reconstruction.ProjectiveTests.affineMap,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumMap,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumMap_apply,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumMap_bijective,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumMap_natural,
  SHIGURE.Reconstruction.ProjectiveTests.globalPoint,
  SHIGURE.Reconstruction.ProjectiveTests.globalPoint_map,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumTensor,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumPoints,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumPoints_apply,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumPoints_natural,
  SHIGURE.Reconstruction.ProjectiveTests.spectrumPoints_global,
  SHIGURE.Reconstruction.ProjectiveTests.Summand.fixed,
  SHIGURE.Reconstruction.ProjectiveTests.Summand.inclusion,
  SHIGURE.Reconstruction.ProjectiveTests.Summand.tensor_subsingleton_iff,
  SHIGURE.Reconstruction.ProjectiveTests.Summand.points_subsingleton_iff,
  SHIGURE.Reconstruction.ProjectiveTests.Summand.projection_test,
  SHIGURE.Reconstruction.ProjectiveTests.push,
  SHIGURE.Reconstruction.ProjectiveTests.push_tmul,
  SHIGURE.Reconstruction.ProjectiveTests.push_id,
  SHIGURE.Reconstruction.ProjectiveTests.push_comp,
  SHIGURE.Reconstruction.ProjectiveTests.push_map,
  SHIGURE.Reconstruction.ProjectiveTests.Graph.app,
  SHIGURE.Reconstruction.ProjectiveTests.Graph.graph_iff,
  SHIGURE.Reconstruction.ProjectiveTests.Graph.ext,
  SHIGURE.Reconstruction.ProjectiveTests.Graph.natural,
  SHIGURE.Reconstruction.ProjectiveTests.Graph.ofValues,
  SHIGURE.Reconstruction.ProjectiveTests.Graph.app_ofValues,
  SHIGURE.Reconstruction.ProjectiveTests.Graph.comp,
  SHIGURE.Reconstruction.ProjectiveTests.Graph.comp_app,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.read,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.read_app,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.testMap,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.assemble,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.base_test,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.testMap_eq,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.assemble_read,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.read_assemble,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.equiv,
  SHIGURE.Reconstruction.ProjectiveTests.LinearGraph.graph_comp,
  SHIGURE.Reconstruction.ProjectiveTests.testMap,
  SHIGURE.Reconstruction.ProjectiveTests.pullUnit_comp,
  SHIGURE.Reconstruction.ProjectiveTests.pullSections,
  SHIGURE.Reconstruction.ProjectiveTests.pullSections_testSection,
  SHIGURE.Reconstruction.ProjectiveTests.pullSections_sectionMap,
  SHIGURE.Reconstruction.ProjectiveTests.pointEquiv_pullback,
  SHIGURE.Reconstruction.ProjectiveTests.pointEquiv_over,
  SHIGURE.Reconstruction.ProjectiveTests.pointEquiv_map,
  SHIGURE.Reconstruction.ProjectiveTests.testAlgebra,
  SHIGURE.Reconstruction.ProjectiveTests.testAlgebra_map,
  SHIGURE.Reconstruction.ProjectiveTests.sheaf,
  SHIGURE.Reconstruction.ProjectiveTests.Sections,
  SHIGURE.Reconstruction.ProjectiveTests.sectionModule,
  SHIGURE.Reconstruction.ProjectiveTests.pullUnit,
  SHIGURE.Reconstruction.ProjectiveTests.baseSection,
  SHIGURE.Reconstruction.ProjectiveTests.baseSection_add,
  SHIGURE.Reconstruction.ProjectiveTests.baseSection_smul,
  SHIGURE.Reconstruction.ProjectiveTests.baseSection_map,
  SHIGURE.Reconstruction.ProjectiveTests.testSection,
  SHIGURE.Reconstruction.ProjectiveTests.testSection_smul,
  SHIGURE.Reconstruction.ProjectiveTests.sectionMap,
  SHIGURE.Reconstruction.ProjectiveTests.sectionMap_tmul,
  SHIGURE.Reconstruction.ProjectiveTests.sectionAction,
  SHIGURE.Reconstruction.ProjectiveTests.sectionAction_id,
  SHIGURE.Reconstruction.ProjectiveTests.sectionAction_comp,
  SHIGURE.Reconstruction.ProjectiveTests.sectionActionAdd,
  SHIGURE.Reconstruction.ProjectiveTests.testSection_map,
  SHIGURE.Reconstruction.ProjectiveTests.sectionMap_map,
  SHIGURE.Reconstruction.ProjectiveTests.exists_decomposition,
  SHIGURE.Reconstruction.ProjectiveTests.tensor_decomposition,
  SHIGURE.Reconstruction.ProjectiveTests.sections_decomposition,
  SHIGURE.Reconstruction.ProjectiveTests.sectionMap_bijective,
  SHIGURE.Reconstruction.ProjectiveTests.sectionEquiv,
  SHIGURE.Reconstruction.ProjectiveTests.pointEquiv,
  SHIGURE.Reconstruction.ProjectiveTests.pointEquiv_top,
  SHIGURE.Reconstruction.ProjectiveTests.line,
  SHIGURE.Reconstruction.ProjectiveTests.unitCoordinates,
  SHIGURE.Reconstruction.ProjectiveTests.unitCoordinates_apply,
  SHIGURE.Reconstruction.ProjectiveTests.lineCoordinates,
  SHIGURE.Reconstruction.ProjectiveTests.lineCoordinates_one,
  SHIGURE.Reconstruction.ProjectiveTests.lineCoordinates_sectionMap,
  SHIGURE.Reconstruction.ProjectiveTests.line_bijective
]

end SHIGURE.AxiomAudit.Part7ProjectivePoints

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7ProjectivePoints
