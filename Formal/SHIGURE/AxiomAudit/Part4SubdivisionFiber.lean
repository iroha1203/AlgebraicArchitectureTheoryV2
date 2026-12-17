import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberBlocks
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberPoints
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberPrivate
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFiberSolutions

/-! # Kernel audit for the internal fibers of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionFiber

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.actual_private,
  SHIGURE.Ariadne.Subdivision.Factor.private_square,
  SHIGURE.Ariadne.Subdivision.Factor.private_range,
  SHIGURE.Ariadne.Subdivision.Factor.kernelPair,
  SHIGURE.Ariadne.Subdivision.Factor.privateKernel,
  SHIGURE.Ariadne.Subdivision.Factor.supplement,
  SHIGURE.Ariadne.Subdivision.Factor.localFaceLine,
  SHIGURE.Ariadne.Subdivision.Factor.pad_smul,
  SHIGURE.Ariadne.Subdivision.Factor.localEdgeLine,
  SHIGURE.Ariadne.Subdivision.direction,
  SHIGURE.Ariadne.Subdivision.internal_loop,
  SHIGURE.Ariadne.Subdivision.Factor.sectionOf,
  SHIGURE.Ariadne.Subdivision.Factor.targetPoints,
  SHIGURE.Ariadne.Subdivision.Factor.target_points_public,
  SHIGURE.Ariadne.Subdivision.Factor.target_points_recov,
  SHIGURE.Ariadne.Subdivision.Factor.target_points_restore,
  SHIGURE.Ariadne.Subdivision.Factor.linearPair,
  SHIGURE.Ariadne.Subdivision.Factor.private_iff,
  SHIGURE.Ariadne.Subdivision.Factor.privateLine,
  SHIGURE.Ariadne.Subdivision.Factor.targetUnsplit,
  SHIGURE.Ariadne.Subdivision.Factor.targetSolutions,
  SHIGURE.Ariadne.Subdivision.Factor.target_solutions_public
]

end SHIGURE.AxiomAudit.Part4SubdivisionFiber

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionFiber
