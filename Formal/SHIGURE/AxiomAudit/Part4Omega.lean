import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.OmegaData
import Formal.SHIGURE.Part4.Ariadne.OmegaEquivalence
import Formal.SHIGURE.Part4.Ariadne.OmegaExample
import Formal.SHIGURE.Part4.Ariadne.OmegaKernel
import Formal.SHIGURE.Part4.Ariadne.OmegaRange
import Formal.SHIGURE.Part4.Ariadne.OmegaTest
import Formal.SHIGURE.Part4.Ariadne.OmegaValue

/-! # Kernel audit for the quotient isomorphism of Theorem 11.6 -/

namespace SHIGURE.AxiomAudit.Part4Omega

/-- The Section 11.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Omega.changes,
  SHIGURE.Ariadne.Omega.ObstructionGroup,
  SHIGURE.Ariadne.Omega.restrictions,
  SHIGURE.Ariadne.Omega.project,
  SHIGURE.Ariadne.Omega.equivalence,
  SHIGURE.Ariadne.Omega.equivalence_project,
  SHIGURE.Ariadne.ReferenceExample.projected_same,
  SHIGURE.Ariadne.ReferenceExample.loop_kernel_ne_bot,
  SHIGURE.Ariadne.Omega.kernel_eq,
  SHIGURE.Ariadne.Omega.homology_lift_zero_iff,
  SHIGURE.Ariadne.Omega.range_eq,
  SHIGURE.Ariadne.ReferenceExample.constantLoops_quotient,
  SHIGURE.Ariadne.Omega.obstruction,
  SHIGURE.Ariadne.Omega.obstruction_value
]

end SHIGURE.AxiomAudit.Part4Omega

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Omega
