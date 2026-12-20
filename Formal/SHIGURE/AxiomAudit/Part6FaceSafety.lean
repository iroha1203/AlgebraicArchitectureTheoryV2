import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Basis
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Cellular
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Closed
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Coefficients
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Comparison
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Coordinates
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Decide
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Examples
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Finite
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Image
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Injective
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Kernel
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Matrix
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Numbering
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Pivots
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Point
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Primitive
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Projection
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Quotient
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Rank
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Relations
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Representatives
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Safe
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Stage
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Surjective
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Tests
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Visible

/-! # Kernel audit for support comparisons in finite cell tables -/

namespace SHIGURE.AxiomAudit.Part6FaceSafety

/-- Section 20.6. The same loop has different tests with and without a face. -/
theorem check_face (k : Type*) [Field k] :
    (LawSupport.FaceTest.Example.data Unit).Safe k ∧
      ¬ (LawSupport.FaceTest.Example.data Empty).Safe k :=
  ⟨LawSupport.FaceTest.Example.filled_safe k, fun h =>
    LawSupport.FaceTest.Example.bare_fails k (h Set.univ)⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.LawSupport.FaceTest.Numbers,
  SHIGURE.LawSupport.FaceTest.Numbers.vertices,
  SHIGURE.LawSupport.FaceTest.Numbers.edges,
  SHIGURE.LawSupport.FaceTest.Numbers.faces,
  SHIGURE.LawSupport.FaceTest.Numbers.v,
  SHIGURE.LawSupport.FaceTest.Numbers.e,
  SHIGURE.LawSupport.FaceTest.Numbers.f,
  SHIGURE.LawSupport.FaceTest.Index.numbers,
  SHIGURE.LawSupport.FaceTest.Numbers.facesMatrix,
  SHIGURE.LawSupport.FaceTest.Numbers.cycles,
  SHIGURE.LawSupport.FaceTest.Numbers.cycleCoords,
  SHIGURE.LawSupport.FaceTest.Numbers.cycle,
  SHIGURE.LawSupport.FaceTest.Numbers.cycle_closed,
  SHIGURE.LawSupport.FaceTest.Numbers.cycleCoords_cycle,
  SHIGURE.LawSupport.FaceTest.Numbers.cycle_cycleCoords,
  SHIGURE.LawSupport.FaceTest.d₀,
  SHIGURE.LawSupport.FaceTest.d₁,
  SHIGURE.LawSupport.FaceTest.pull,
  SHIGURE.LawSupport.FaceTest.d₀_eq,
  SHIGURE.LawSupport.FaceTest.d₁_eq,
  SHIGURE.LawSupport.FaceTest.pull_eq,
  SHIGURE.LawSupport.FaceTest.closed_iff,
  SHIGURE.LawSupport.FaceTest.boundary_iff,
  SHIGURE.LawSupport.FaceTest.class_zero,
  SHIGURE.LawSupport.FaceTest.class_eq,
  SHIGURE.LawSupport.FaceTest.coefficients,
  SHIGURE.LawSupport.FaceTest.coefficients_kernelMatrix,
  SHIGURE.LawSupport.FaceTest.kernelMatrix_coefficients,
  SHIGURE.LawSupport.FaceTest.comparison_iff,
  SHIGURE.LawSupport.FaceTest.test,
  SHIGURE.LawSupport.FaceTest.Numbers.dimension,
  SHIGURE.LawSupport.FaceTest.Numbers.coordinates,
  SHIGURE.LawSupport.FaceTest.Numbers.representative,
  SHIGURE.LawSupport.FaceTest.Numbers.representative_closed,
  SHIGURE.LawSupport.FaceTest.Numbers.coordinates_representative,
  SHIGURE.LawSupport.FaceTest.Numbers.coordinates_zero,
  SHIGURE.LawSupport.FaceTest.rank_iff_conditions,
  SHIGURE.LawSupport.FaceTest.testNumbered,
  SHIGURE.LawSupport.FaceTest.testTables,
  SHIGURE.LawSupport.FaceTest.Example.point_iff,
  SHIGURE.LawSupport.FaceTest.Example.at_iff,
  SHIGURE.LawSupport.FaceTest.Example.filled_safe,
  SHIGURE.LawSupport.FaceTest.Example.bare_fails,
  SHIGURE.LawSupport.FaceTest.Example.fullMap,
  SHIGURE.LawSupport.FaceTest.Example.fullMap_compatible,
  SHIGURE.LawSupport.FaceTest.Example.filled_conditions,
  SHIGURE.LawSupport.FaceTest.Example.bare_conditions,
  SHIGURE.LawSupport.FaceTest.decideLifts,
  SHIGURE.LawSupport.FaceTest.residual,
  SHIGURE.LawSupport.FaceTest.liftResidual,
  SHIGURE.LawSupport.FaceTest.residual_lift,
  SHIGURE.LawSupport.FaceTest.residual_zero,
  SHIGURE.LawSupport.FaceTest.injective_iff,
  SHIGURE.LawSupport.FaceTest.Lifts,
  SHIGURE.LawSupport.FaceTest.lifts_iff_columns,
  SHIGURE.LawSupport.FaceTest.decideMatrix,
  SHIGURE.LawSupport.FaceTest.Numbers.comparisonMatrix,
  SHIGURE.LawSupport.FaceTest.Numbers.comparison_apply,
  SHIGURE.LawSupport.FaceTest.Numbers.comparisonMatrix_eq,
  SHIGURE.LawSupport.FaceTest.Numbers.comparisonMatrix_mulVec,
  SHIGURE.LawSupport.FaceTest.Numbers.comparisonMatrix_iff,
  SHIGURE.LawSupport.FaceTest.coords,
  SHIGURE.LawSupport.FaceTest.matrix,
  SHIGURE.LawSupport.FaceTest.matrix_eq,
  SHIGURE.LawSupport.FaceTest.matrix_mulVec,
  SHIGURE.LawSupport.FaceTest.matrix_lifts_iff,
  SHIGURE.LawSupport.FaceTest.rank_eq_pivots,
  SHIGURE.LawSupport.FaceTest.comparison_rank_iff,
  SHIGURE.LawSupport.FaceTest.Example.point,
  SHIGURE.LawSupport.FaceTest.Example.loop,
  SHIGURE.LawSupport.FaceTest.Example.all,
  SHIGURE.LawSupport.FaceTest.Example.all_mono,
  SHIGURE.LawSupport.FaceTest.Example.collapse,
  SHIGURE.LawSupport.FaceTest.Example.data,
  SHIGURE.LawSupport.FaceTest.Example.allTable,
  SHIGURE.LawSupport.FaceTest.Example.pointTable,
  SHIGURE.LawSupport.FaceTest.Example.loopTable,
  SHIGURE.LawSupport.FaceTest.testAt,
  SHIGURE.LawSupport.FaceTest.left,
  SHIGURE.LawSupport.FaceTest.right,
  SHIGURE.LawSupport.FaceTest.pair,
  SHIGURE.LawSupport.FaceTest.pair_eq_iff,
  SHIGURE.LawSupport.FaceTest.Numbers.readClass,
  SHIGURE.LawSupport.FaceTest.Numbers.closedRep,
  SHIGURE.LawSupport.FaceTest.Numbers.readClass_surjective,
  SHIGURE.LawSupport.FaceTest.Numbers.readClass_kernel,
  SHIGURE.LawSupport.FaceTest.Numbers.basisEquiv,
  SHIGURE.LawSupport.FaceTest.Numbers.basisEquiv_classOf,
  SHIGURE.LawSupport.FaceTest.Numbers.basisEquiv_symm,
  SHIGURE.LawSupport.FaceTest.injective_iff_rank,
  SHIGURE.LawSupport.FaceTest.surjective_iff_rank,
  SHIGURE.LawSupport.FaceTest.testRank,
  SHIGURE.LawSupport.FaceTest.Numbers.relations,
  SHIGURE.LawSupport.FaceTest.Numbers.relations_mulVec,
  SHIGURE.LawSupport.FaceTest.Numbers.relations_iff,
  SHIGURE.LawSupport.FaceTest.comparison,
  SHIGURE.LawSupport.FaceTest.image_val,
  SHIGURE.LawSupport.FaceTest.comparison_class,
  SHIGURE.LawSupport.FaceTest.image_zero,
  SHIGURE.LawSupport.FaceTest.image_eq,
  SHIGURE.LawSupport.FaceTest.safe_iff_finset,
  SHIGURE.LawSupport.FaceTest.testSafe,
  SHIGURE.LawSupport.FaceTest.testLaws,
  SHIGURE.LawSupport.FaceTest.failures,
  SHIGURE.LawSupport.FaceTest.mem_failures,
  SHIGURE.LawSupport.FaceTest.failures_nonempty,
  SHIGURE.LawSupport.FaceTest.system,
  SHIGURE.LawSupport.FaceTest.target,
  SHIGURE.LawSupport.FaceTest.system_eq,
  SHIGURE.LawSupport.FaceTest.system_zero,
  SHIGURE.LawSupport.FaceTest.Reflects,
  SHIGURE.LawSupport.FaceTest.Reaches,
  SHIGURE.LawSupport.FaceTest.surjective_iff,
  SHIGURE.LawSupport.FaceTest.Example.inclusion,
  SHIGURE.LawSupport.FaceTest.Example.inclusion_compatible,
  SHIGURE.LawSupport.FaceTest.Example.inclusion_fails,
  SHIGURE.LawSupport.FaceTest.Example.lifts_identity,
  SHIGURE.LawSupport.FaceTest.Example.not_lifts_zero,
  SHIGURE.LawSupport.FaceTest.Example.decideMatrix_pair,
  SHIGURE.LawSupport.FaceTest.Example.accept_filled,
  SHIGURE.LawSupport.FaceTest.Example.reject_bare,
  SHIGURE.LawSupport.FaceTest.Example.filled_failures,
  SHIGURE.LawSupport.FaceTest.Example.bare_failures,
  SHIGURE.LawSupport.FaceTest.Index,
  SHIGURE.LawSupport.FaceTest.Table,
  SHIGURE.LawSupport.FaceTest.Table.hasV,
  SHIGURE.LawSupport.FaceTest.Table.hasE,
  SHIGURE.LawSupport.FaceTest.Table.hasF,
  SHIGURE.LawSupport.FaceTest.enumerate,
  SHIGURE.LawSupport.FaceTest.Table.visible,
  SHIGURE.LawSupport.FaceTest.Index.vertices,
  SHIGURE.LawSupport.FaceTest.Index.edges,
  SHIGURE.LawSupport.FaceTest.Index.faces,
  SHIGURE.LawSupport.FaceTest.Index.vertexEq,
  SHIGURE.LawSupport.FaceTest.Index.edgeEq,
  SHIGURE.LawSupport.FaceTest.Index.faceEq,
  SHIGURE.LawSupport.FaceTest.Table.toIndex
]

end SHIGURE.AxiomAudit.Part6FaceSafety

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6FaceSafety
