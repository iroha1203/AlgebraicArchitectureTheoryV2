import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionApplications
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionData
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionDetect
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionExample
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionExchange
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionGlobal
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionJoint
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionPieces
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionPolynomial
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionPull
import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionStrong

/-! # Kernel audit for detection on coefficient overlaps in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4CoeffRestriction

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolyBridge.coefficient_tests,
  SHIGURE.PolyBridge.coefficient_exchange,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.onCharts,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.onPairs,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.reduct,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.valid_move,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.valid_iff_joint,
  SHIGURE.PolyBridge.Example.diagram_contrast,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.jointExchange,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.jointExchange_hom,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.compareReductIso,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.compareReductIso_hom_app,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.compareReductIso_inv_app,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.jointChange,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.atIndex,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.joint_faithful,
  SHIGURE.PolyBridge.pieces,
  SHIGURE.PolyBridge.pieces_faithful,
  SHIGURE.PolyBridge.diagram,
  SHIGURE.PolyBridge.diagramCut,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.pull_edge,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.toStrongTrans,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.toStrongTrans_app,
  SHIGURE.CoeffPairs.Nerve.DiagramRestriction.toStrongTrans_naturality
]

end SHIGURE.AxiomAudit.Part4CoeffRestriction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CoeffRestriction
