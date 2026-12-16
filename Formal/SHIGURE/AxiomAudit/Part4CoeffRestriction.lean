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
  SHIGURE.CoeffPairs.Nerve.Restriction,
  SHIGURE.CoeffPairs.Nerve.Restriction.onCharts,
  SHIGURE.CoeffPairs.Nerve.Restriction.onPairs,
  SHIGURE.CoeffPairs.Nerve.Restriction.reduct,
  SHIGURE.CoeffPairs.Nerve.Restriction.valid_move,
  SHIGURE.CoeffPairs.Nerve.Restriction.valid_iff_joint,
  SHIGURE.PolyBridge.Example.diagram_contrast,
  SHIGURE.CoeffPairs.Nerve.Restriction.jointExchange,
  SHIGURE.CoeffPairs.Nerve.Restriction.jointExchange_hom,
  SHIGURE.CoeffPairs.Nerve.Restriction.compareReductIso,
  SHIGURE.CoeffPairs.Nerve.Restriction.compareReductIso_hom_app,
  SHIGURE.CoeffPairs.Nerve.Restriction.compareReductIso_inv_app,
  SHIGURE.CoeffPairs.Nerve.Restriction.jointChange,
  SHIGURE.CoeffPairs.Nerve.Restriction.atIndex,
  SHIGURE.CoeffPairs.Nerve.Restriction.joint_faithful,
  SHIGURE.PolyBridge.pieces,
  SHIGURE.PolyBridge.pieces_faithful,
  SHIGURE.PolyBridge.diagram,
  SHIGURE.PolyBridge.diagramCut,
  SHIGURE.CoeffPairs.Nerve.Restriction.pull_edge,
  SHIGURE.CoeffPairs.Nerve.Restriction.toStrongTrans,
  SHIGURE.CoeffPairs.Nerve.Restriction.toStrongTrans_app,
  SHIGURE.CoeffPairs.Nerve.Restriction.toStrongTrans_naturality
]

end SHIGURE.AxiomAudit.Part4CoeffRestriction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CoeffRestriction
