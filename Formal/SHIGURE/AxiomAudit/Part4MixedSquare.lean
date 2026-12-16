import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareCoefficient
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareCore
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareDeclaration
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareExample
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareOverlap
import Formal.SHIGURE.Part4.DoubleDescent.MixedSquareTwoThree

/-! # Kernel audit for the mixed compatibility obstruction in Example 10.5 -/

namespace SHIGURE.AxiomAudit.Part4MixedSquare

/-- The Section 10.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.MixedSquare.Example.pull_identity,
  SHIGURE.MixedSquare.Example.pull_swap,
  SHIGURE.MixedSquare.Example.coeffCharts,
  SHIGURE.MixedSquare.Example.coeffCharts_transition,
  SHIGURE.MixedSquare.Example.coeffCharts_transition_hom,
  SHIGURE.MixedSquare.Example.coeffCharts_transitionAt,
  SHIGURE.MixedSquare.Example.coeffCharts_coherent,
  SHIGURE.MixedSquare.Edges,
  SHIGURE.MixedSquare.Edges.Mixed,
  SHIGURE.MixedSquare.Edges.Identifications,
  SHIGURE.MixedSquare.Edges.mixed_of_identifications,
  SHIGURE.MixedSquare.Edges.identify,
  SHIGURE.MixedSquare.Edges.mixed_iff,
  SHIGURE.MixedSquare.Example.isolated,
  SHIGURE.MixedSquare.Example.context,
  SHIGURE.MixedSquare.Example.declarationCover,
  SHIGURE.MixedSquare.Example.contexts_ne,
  SHIGURE.MixedSquare.Example.shared,
  SHIGURE.MixedSquare.Example.declarationModel,
  SHIGURE.MixedSquare.Example.declarationData,
  SHIGURE.MixedSquare.Example.theta,
  SHIGURE.MixedSquare.Example.theta_false_true,
  SHIGURE.MixedSquare.Example.theta_self,
  SHIGURE.MixedSquare.Example.theta_comp,
  SHIGURE.MixedSquare.Example.two,
  SHIGURE.MixedSquare.Example.swap,
  SHIGURE.MixedSquare.Example.swap_ne,
  SHIGURE.MixedSquare.Example.edges,
  SHIGURE.MixedSquare.Example.mixed_iff,
  SHIGURE.MixedSquare.Example.contrast,
  SHIGURE.MixedSquare.Example.overlap,
  SHIGURE.MixedSquare.Example.overlap_iff,
  SHIGURE.MixedSquare.Example.consistent,
  SHIGURE.MixedSquare.Example.impossible,
  SHIGURE.MixedSquare.Example.no_global,
  SHIGURE.MixedSquare.Example.opens,
  SHIGURE.MixedSquare.Example.commonPoint,
  SHIGURE.MixedSquare.Example.obstruction
]

end SHIGURE.AxiomAudit.Part4MixedSquare

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MixedSquare
