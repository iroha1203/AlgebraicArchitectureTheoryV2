import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialApply
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialBase
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialBounds
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCarrier
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCoefficients
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCompare
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialComponents
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCoordinates
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialEndpoints
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFiberExt
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixed
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedComponents
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedEquality
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedRoutes
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedSolutions
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedSquare
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialIdentification
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialInterchange
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialKeep
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialLinear
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialLoop
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialMap
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialMeaning
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModelMap
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModelTest
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialModels
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialNeg
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialObject
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPart
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPiece
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPointComp
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPoints
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPullIso
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialReading
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialRecords
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialRoutes
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialRules
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialSolutionTest
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialSolutions
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialSquare
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialTwice

/-! # 第14章 §14.5　多項式方式の protocol と解族の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ProtocolPolynomial

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Execution.Marked.Poly.solutionIso,
  SHIGURE.Transport.Execution.Marked.Poly.fixedSolutionIso,
  SHIGURE.Transport.Execution.Marked.Poly.baseInitial,
  SHIGURE.Transport.Execution.Marked.Poly.baseRule,
  SHIGURE.Transport.Execution.Marked.Poly.baseComparisons,
  SHIGURE.Transport.Execution.Marked.Poly.baseReading,
  SHIGURE.Transport.Execution.Marked.Poly.main_base,
  SHIGURE.Transport.Execution.Marked.Poly.Bounds,
  SHIGURE.Transport.Execution.Marked.Poly.degree,
  SHIGURE.Transport.Execution.Marked.Poly.Bounds.keep,
  SHIGURE.Transport.Execution.Marked.Poly.Within,
  SHIGURE.Transport.Execution.Marked.Poly.Typed,
  SHIGURE.Transport.Execution.Marked.Poly.Within.keep,
  SHIGURE.Transport.Execution.Marked.Poly.Within.change,
  SHIGURE.Transport.Execution.Marked.Poly.Typed.keep,
  SHIGURE.Transport.Execution.Marked.Poly.Typed.change,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.category,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.points,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.hom_ext,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.pull,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.bounded,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.linear,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.linear_pull,
  SHIGURE.Transport.Execution.Marked.Poly.coefficients,
  SHIGURE.Transport.Execution.Marked.Poly.coefficients_pull,
  SHIGURE.Transport.Execution.Marked.Poly.coefficients_pull_apply,
  SHIGURE.Transport.Execution.Marked.Poly.Within.edge_coefficients,
  SHIGURE.Transport.Execution.Marked.Poly.Within.obs_coefficients,
  SHIGURE.Transport.Execution.Marked.Poly.Within.value_coefficients,
  SHIGURE.Transport.Execution.Marked.Poly.testId,
  SHIGURE.Transport.Execution.Marked.Poly.composite,
  SHIGURE.Transport.Execution.Marked.Poly.composite_eq,
  SHIGURE.Transport.Execution.Marked.Poly.mark_id,
  SHIGURE.Transport.Execution.Marked.Poly.mark_comp,
  SHIGURE.Transport.Execution.Marked.Poly.value_id,
  SHIGURE.Transport.Execution.Marked.Poly.mark_value_comp,
  SHIGURE.Transport.Execution.Marked.Poly.solutions_value,
  SHIGURE.Transport.Execution.Marked.Poly.base_value,
  SHIGURE.Transport.Execution.Marked.Poly.solutions_iso,
  SHIGURE.Transport.Execution.Marked.Poly.base_iso,
  SHIGURE.Transport.Execution.Marked.Poly.join_mem,
  SHIGURE.Transport.Execution.Marked.Poly.coefficient_map,
  SHIGURE.Transport.Execution.Marked.Poly.coordinate_eval,
  SHIGURE.Transport.Execution.Marked.Poly.value_eval,
  SHIGURE.Transport.Execution.Marked.Poly.mark_coordinates,
  SHIGURE.Transport.Execution.Marked.Poly.value_coordinates,
  SHIGURE.Transport.Execution.Marked.Poly.endpoints,
  SHIGURE.Transport.Execution.Marked.Poly.base_naturality,
  SHIGURE.Transport.Execution.Marked.Poly.baseId,
  SHIGURE.Transport.Execution.Marked.Poly.baseId_natural,
  SHIGURE.Transport.Execution.Marked.Poly.baseEndpoints,
  SHIGURE.Transport.Execution.Marked.Poly.functor_ext,
  SHIGURE.Transport.Execution.Marked.Poly.end_ext,
  SHIGURE.Transport.Execution.Marked.Poly.sol_ext,
  SHIGURE.Transport.Execution.Marked.Poly.comparison_ext,
  SHIGURE.Transport.Execution.Marked.Poly.diagram,
  SHIGURE.Transport.Execution.Marked.Poly.diagramIso,
  SHIGURE.Transport.Execution.Marked.Poly.pieceId,
  SHIGURE.Transport.Execution.Marked.Poly.piece_map,
  SHIGURE.Transport.Execution.Marked.Poly.piece_natural,
  SHIGURE.Transport.Execution.Marked.Poly.pieceIso,
  SHIGURE.Transport.Execution.Marked.Poly.baseDiagramIso,
  SHIGURE.Transport.Execution.Marked.Poly.Fixed,
  SHIGURE.Transport.Execution.Marked.Poly.fixed,
  SHIGURE.Transport.Execution.Marked.Poly.baseFixed,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_iso,
  SHIGURE.Transport.Execution.Marked.Poly.cancel_ids,
  SHIGURE.Transport.Execution.Marked.Poly.base_fixed_app,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_app,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_obs,
  SHIGURE.Transport.Execution.Marked.Poly.piece_ext,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_ext,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_objects,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_interchange,
  SHIGURE.Transport.Execution.Marked.Poly.fixedAcross,
  SHIGURE.Transport.Execution.Marked.Poly.fixedDown,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_first,
  SHIGURE.Transport.Execution.Marked.Poly.forget,
  SHIGURE.Transport.Execution.Marked.Poly.WithFixed,
  SHIGURE.Transport.Execution.Marked.Poly.fixedSolutions,
  SHIGURE.Transport.Execution.Marked.Poly.baseFixedSolutions,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_identification,
  SHIGURE.Transport.Execution.Marked.Poly.fixed_arrows,
  SHIGURE.Transport.Execution.Marked.Poly.same_value,
  SHIGURE.Transport.Execution.Marked.Poly.across_iso,
  SHIGURE.Transport.Execution.Marked.Poly.down_iso,
  SHIGURE.Transport.Execution.Marked.Poly.identification,
  SHIGURE.Transport.Execution.Marked.Poly.objects,
  SHIGURE.Transport.Execution.Marked.Poly.map_heq,
  SHIGURE.Transport.Execution.Marked.Poly.admitted_heq,
  SHIGURE.Transport.Execution.Marked.Poly.across_map,
  SHIGURE.Transport.Execution.Marked.Poly.down_map,
  SHIGURE.Transport.Execution.Marked.Poly.arrows,
  SHIGURE.Transport.Execution.Marked.Poly.interchange,
  SHIGURE.Transport.Execution.Marked.Poly.keepInitial,
  SHIGURE.Transport.Execution.Marked.Poly.keepRule,
  SHIGURE.Transport.Execution.Marked.Poly.keepComparisons,
  SHIGURE.Transport.Execution.Marked.Poly.reading,
  SHIGURE.Transport.Execution.Marked.Poly.main_keep,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.linear_injective,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.linearMaps,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.multiplicative,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.pull_linear,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.homEquiv,
  SHIGURE.Transport.Execution.Marked.Poly.Test.readZero,
  SHIGURE.Transport.Execution.Marked.Poly.Test.observed,
  SHIGURE.Transport.Execution.Marked.Poly.Test.over,
  SHIGURE.Transport.Execution.Marked.Poly.Test.different,
  SHIGURE.Transport.Execution.Marked.Poly.Test.bound,
  SHIGURE.Transport.Execution.Marked.Poly.Test.trial,
  SHIGURE.Transport.Execution.Marked.Poly.Test.fits,
  SHIGURE.Transport.Execution.Marked.Poly.Test.fails,
  SHIGURE.Transport.Execution.Marked.Poly.Test.typed,
  SHIGURE.Transport.Execution.Marked.Poly.Test.untyped,
  SHIGURE.Transport.Execution.Marked.Poly.Test.loses_edge,
  SHIGURE.Transport.Execution.Marked.Poly.keepPart,
  SHIGURE.Transport.Execution.Marked.Poly.keep,
  SHIGURE.Transport.Execution.Marked.Poly.changePart,
  SHIGURE.Transport.Execution.Marked.Poly.baseChange,
  SHIGURE.Transport.Execution.Marked.Poly.keep_change_part,
  SHIGURE.Transport.Execution.Marked.Poly.keep_change,
  SHIGURE.Transport.Execution.Marked.Poly.Model.iso,
  SHIGURE.Transport.Execution.Marked.Poly.source,
  SHIGURE.Transport.Execution.Marked.Poly.target,
  SHIGURE.Transport.Execution.Marked.Poly.arrow,
  SHIGURE.Transport.Execution.Marked.Poly.meaning,
  SHIGURE.Transport.Execution.Marked.Poly.selectModel,
  SHIGURE.Transport.Execution.Marked.Poly.pullModel,
  SHIGURE.Transport.Execution.Marked.Poly.selectModel_forget,
  SHIGURE.Transport.Execution.Marked.Poly.pullModel_forget,
  SHIGURE.Transport.Execution.Marked.Poly.selectModel_pullModel,
  SHIGURE.Transport.Execution.Marked.Poly.Test.selectModel_not_full,
  SHIGURE.Transport.Execution.Marked.Poly.Model,
  SHIGURE.Transport.Execution.Marked.Poly.Model.category,
  SHIGURE.Transport.Execution.Marked.Poly.Model.hom_ext,
  SHIGURE.Transport.Execution.Marked.Poly.Model.forget,
  SHIGURE.Transport.Execution.Marked.Poly.Model.faithful,
  SHIGURE.Transport.Execution.Marked.Poly.affine_neg,
  SHIGURE.Transport.Execution.Marked.Poly.linear_neg,
  SHIGURE.Transport.Execution.Marked.Poly.across_obj,
  SHIGURE.Transport.Execution.Marked.Poly.down_obj,
  SHIGURE.Transport.Execution.Marked.Poly.same_record,
  SHIGURE.Transport.Execution.Marked.Poly.Part,
  SHIGURE.Transport.Execution.Marked.Poly.Part.Hom,
  SHIGURE.Transport.Execution.Marked.Poly.Part.Hom.ext,
  SHIGURE.Transport.Execution.Marked.Poly.Part.identity,
  SHIGURE.Transport.Execution.Marked.Poly.Part.comp,
  SHIGURE.Transport.Execution.Marked.Poly.Part.reverse,
  SHIGURE.Transport.Execution.Marked.Poly.Part.groupoid,
  SHIGURE.Transport.Execution.Marked.Poly.Part.forget,
  SHIGURE.Transport.Execution.Marked.Poly.Piece,
  SHIGURE.Transport.Execution.Marked.Poly.Piece.category,
  SHIGURE.Transport.Execution.Marked.Poly.Piece.change,
  SHIGURE.Transport.Execution.Marked.Poly.Piece.take,
  SHIGURE.Transport.Execution.Marked.Poly.point_comp,
  SHIGURE.Transport.Execution.Marked.Poly.point_congr,
  SHIGURE.Transport.Execution.Marked.Poly.point_map,
  SHIGURE.Transport.Execution.Marked.Poly.mark,
  SHIGURE.Transport.Execution.Marked.Poly.value,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.linearIso,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.pullId,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.pullComp,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.pullId_linear,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.pullComp_linear,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.pullId_apply,
  SHIGURE.Transport.Execution.Marked.Poly.Carrier.pullComp_apply,
  SHIGURE.Transport.Execution.Marked.Poly.edges,
  SHIGURE.Transport.Execution.Marked.Poly.sound,
  SHIGURE.Transport.Execution.Marked.Poly.toReading,
  SHIGURE.Transport.Execution.Marked.Poly.History,
  SHIGURE.Transport.Execution.Marked.Poly.underlying,
  SHIGURE.Transport.Execution.Marked.Poly.original,
  SHIGURE.Transport.Execution.Marked.Poly.original_injective,
  SHIGURE.Transport.Execution.Marked.Poly.Initial,
  SHIGURE.Transport.Execution.Marked.Poly.single,
  SHIGURE.Transport.Execution.Marked.Poly.middle_linear,
  SHIGURE.Transport.Execution.Marked.Poly.join,
  SHIGURE.Transport.Execution.Marked.Poly.original_join,
  SHIGURE.Transport.Execution.Marked.Poly.across,
  SHIGURE.Transport.Execution.Marked.Poly.down,
  SHIGURE.Transport.Execution.Marked.Poly.data,
  SHIGURE.Transport.Execution.Marked.Poly.records,
  SHIGURE.Transport.Execution.Marked.Poly.presentation,
  SHIGURE.Transport.Execution.Marked.Poly.rules,
  SHIGURE.Transport.Execution.Marked.Poly.Admitted,
  SHIGURE.Transport.Execution.Marked.Poly.main,
  SHIGURE.Transport.Execution.Marked.Poly.valid,
  SHIGURE.Transport.Execution.Marked.Poly.valid_single,
  SHIGURE.Transport.Execution.Marked.Poly.valid_join,
  SHIGURE.Transport.Execution.Marked.Poly.Test.input,
  SHIGURE.Transport.Execution.Marked.Poly.Test.probe,
  SHIGURE.Transport.Execution.Marked.Poly.Test.anchor,
  SHIGURE.Transport.Execution.Marked.Poly.Test.witness,
  SHIGURE.Transport.Execution.Marked.Poly.Test.reduce,
  SHIGURE.Transport.Execution.Marked.Poly.Test.triangle,
  SHIGURE.Transport.Execution.Marked.Poly.Test.region,
  SHIGURE.Transport.Execution.Marked.Poly.Test.maps,
  SHIGURE.Transport.Execution.Marked.Poly.Test.commute,
  SHIGURE.Transport.Execution.Marked.Poly.formula,
  SHIGURE.Transport.Execution.Marked.Poly.Sol,
  SHIGURE.Transport.Execution.Marked.Poly.respects,
  SHIGURE.Transport.Execution.Marked.Poly.solutions,
  SHIGURE.Transport.Execution.Marked.Poly.base_respects,
  SHIGURE.Transport.Execution.Marked.Poly.baseSolutions,
  SHIGURE.Transport.Execution.Marked.Poly.Test.axis,
  SHIGURE.Transport.Execution.Marked.Poly.Test.power,
  SHIGURE.Transport.Execution.Marked.Poly.Test.two,
  SHIGURE.Transport.Execution.Marked.Poly.Test.not_one,
  SHIGURE.Transport.Execution.Marked.Poly.Test.minus,
  SHIGURE.Transport.Execution.Marked.Poly.Test.minus_app,
  SHIGURE.Transport.Execution.Marked.Poly.Test.minus_linear,
  SHIGURE.Transport.Execution.Marked.Poly.Test.not_odd,
  SHIGURE.Transport.Execution.Marked.Poly.Test.not_linear,
  SHIGURE.Transport.Execution.Marked.Poly.underlying_faithful,
  SHIGURE.Transport.Execution.Marked.Poly.keep_underlying,
  SHIGURE.Transport.Execution.Marked.Poly.keep_twice
]

end SHIGURE.AxiomAudit.Part5ProtocolPolynomial

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ProtocolPolynomial
