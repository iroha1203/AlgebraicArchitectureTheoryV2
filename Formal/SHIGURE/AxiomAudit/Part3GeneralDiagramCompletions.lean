import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.CoconeCompletionEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionShapeRestriction
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramObjectReplacement
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramStrictificationExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PointedSquareCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictDiagramCompletion

/-! # General fixed-diagram completions and their comparisons -/

namespace SHIGURE.AxiomAudit.Part3GeneralDiagramCompletions

/-- Kernel-checked anchor for the general diagram completion audit. -/
theorem audit_anchor (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.ConstrainedChanges.coconeCompletionDiagram,
  SHIGURE.ConstrainedChanges.coconeCompletion,
  SHIGURE.ConstrainedChanges.FixedSquareCompletion,
  SHIGURE.ConstrainedChanges.pushoutCoconeCompletion,
  SHIGURE.ConstrainedChanges.singletonSquareCocone,
  SHIGURE.ConstrainedChanges.singletonSquareCompletion,
  SHIGURE.ConstrainedChanges.singleton_square_distinct_points_do_not_commute,
  SHIGURE.ConstrainedChanges.completionCocone,
  SHIGURE.ConstrainedChanges.completion_comparison_inverse,
  SHIGURE.ConstrainedChanges.completionCoconeMap,
  SHIGURE.ConstrainedChanges.completionToCocone,
  SHIGURE.ConstrainedChanges.coconeCompletionIso,
  SHIGURE.ConstrainedChanges.coconeToCompletion,
  SHIGURE.ConstrainedChanges.completionCoconeIso,
  SHIGURE.ConstrainedChanges.completionCoconeComparison,
  SHIGURE.ConstrainedChanges.coconeCompletionEquivalence,
  SHIGURE.ConstrainedChanges.diagramCompletionChangeFixed,
  SHIGURE.ConstrainedChanges.diagramCompletionPostcompose_fixed,
  SHIGURE.ConstrainedChanges.diagramCompletionPostcompose_map,
  SHIGURE.ConstrainedChanges.diagramCompletionPresentationInverse,
  SHIGURE.ConstrainedChanges.diagramCompletionPresentationUnit,
  SHIGURE.ConstrainedChanges.diagramCompletionPresentationCounit,
  SHIGURE.ConstrainedChanges.diagramCompletionPresentationEquivalence,
  SHIGURE.ConstrainedChanges.diagramCompletionPostcomposeId,
  SHIGURE.ConstrainedChanges.diagramCompletionPostcomposeComp,
  SHIGURE.ConstrainedChanges.diagramCompletionPostcomposeIso,
  SHIGURE.ConstrainedChanges.diagramShapeRestrictionIso,
  SHIGURE.ConstrainedChanges.diagramCompletionShapeRestriction,
  SHIGURE.ConstrainedChanges.diagramCompletionShapeRestriction_fixed,
  SHIGURE.ConstrainedChanges.diagramCompletionShapeRestriction_map,
  SHIGURE.ConstrainedChanges.diagramCompletionShapeRestrictionId,
  SHIGURE.ConstrainedChanges.diagramShapeSquareComp,
  SHIGURE.ConstrainedChanges.diagramCompletionShapeRestrictionComp,
  SHIGURE.ConstrainedChanges.diagramCompletionShapePostcompose,
  SHIGURE.ConstrainedChanges.diagramPostcomposeRestrictionIso,
  SHIGURE.ConstrainedChanges.diagramCompletionPostcompose,
  SHIGURE.ConstrainedChanges.completionReplacedObject,
  SHIGURE.ConstrainedChanges.completionObjectIso,
  SHIGURE.ConstrainedChanges.completionReplacedDiagram,
  SHIGURE.ConstrainedChanges.completionReplacementIso,
  SHIGURE.ConstrainedChanges.completionReplacedIdentification,
  SHIGURE.ConstrainedChanges.completionReplacedObject_fixed,
  SHIGURE.ConstrainedChanges.completionReplacedIdentification_app,
  SHIGURE.ConstrainedChanges.completionReplacedDiagram_fixed,
  SHIGURE.ConstrainedChanges.completionReplacedIdentification_eqToIso,
  SHIGURE.ConstrainedChanges.diagramStrictification,
  SHIGURE.ConstrainedChanges.completionReplacement_fixed_comparison,
  SHIGURE.ConstrainedChanges.diagramStrictificationIso,
  SHIGURE.ConstrainedChanges.strictDiagramCompletion_essSurj,
  SHIGURE.ConstrainedChanges.strictDiagramCompletionEquivalence,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.nonfullInclusion,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.nonfullInclusion_object_injective,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.nonfullInclusion_not_full,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.ordinaryDiagram,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.ordinaryDiagram_left_not_isIso,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.nonfullCompletion,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.nonfullStrictificationEquivalence,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.nonfullStrictReplacement,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.collapsedInclusion,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.collapsedInclusion_not_object_injective,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.collidingFixed,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.collapsedDiagram,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.collapsedCompletion,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.collidingFixed_strict_isEmpty,
  SHIGURE.ConstrainedChanges.DiagramStrictificationExamples.collidingFixed_no_strictification,
  SHIGURE.ConstrainedChanges.squareCompletionEquivalence,
  SHIGURE.ConstrainedChanges.singletonSpan,
  SHIGURE.ConstrainedChanges.singletonSquareCocone_leg,
  SHIGURE.ConstrainedChanges.singletonCocone_leg,
  SHIGURE.ConstrainedChanges.singletonCoconeToPointed,
  SHIGURE.ConstrainedChanges.pointedToSingletonCocone,
  SHIGURE.ConstrainedChanges.singletonCoconePointedEquivalence,
  SHIGURE.ConstrainedChanges.singletonSquarePointedEquivalence,
  SHIGURE.ConstrainedChanges.pointedCoreHomEquiv,
  SHIGURE.ConstrainedChanges.singletonSquareCompletion_apex,
  SHIGURE.ConstrainedChanges.singletonSquarePointedEquivalence_type,
  SHIGURE.ConstrainedChanges.singletonSquarePointedEquivalence_point,
  SHIGURE.ConstrainedChanges.IsStrictDiagramCompletion,
  SHIGURE.ConstrainedChanges.StrictDiagramCompletion,
  SHIGURE.ConstrainedChanges.strictDiagramCompletionObj,
  SHIGURE.ConstrainedChanges.bool_identity_completion_strict,
  SHIGURE.ConstrainedChanges.bool_twisted_completion_not_strict
]

end SHIGURE.AxiomAudit.Part3GeneralDiagramCompletions

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part3GeneralDiagramCompletions
