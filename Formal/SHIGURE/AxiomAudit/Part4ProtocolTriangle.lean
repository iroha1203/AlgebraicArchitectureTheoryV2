import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalComparison
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConcentration
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFree
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFreeIso
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHigh
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPolynomialBase
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalProjective
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalRelative
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalRelativeTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalSignTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalSigns
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalSingle
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTriangle

/-! # Kernel audit for the transitivity triangle and signed complex in Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolTriangle

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Universal.full_quasi,
  SHIGURE.Universal.relativeIso,
  SHIGURE.Universal.concentrated,
  SHIGURE.Universal.term,
  SHIGURE.Universal.arrow,
  SHIGURE.Universal.consecutive_zero,
  SHIGURE.Universal.chain,
  SHIGURE.Universal.chain_d,
  SHIGURE.Universal.K,
  SHIGURE.Universal.basisIso,
  SHIGURE.Universal.chainIso,
  SHIGURE.Universal.freeIso,
  SHIGURE.Universal.high,
  SHIGURE.Universal.lower,
  SHIGURE.Universal.middle,
  SHIGURE.Universal.projectiveIso,
  SHIGURE.Universal.params,
  SHIGURE.Universal.absolute,
  SHIGURE.Universal.structureMap,
  SHIGURE.Universal.parameters_projective,
  SHIGURE.Universal.base_zero,
  SHIGURE.Universal.absolute_zero,
  SHIGURE.Universal.relative_zero,
  SHIGURE.Universal.Test.minus_two,
  SHIGURE.Universal.Test.survives,
  SHIGURE.Universal.Test.generator,
  SHIGURE.Universal.Test.signs,
  SHIGURE.Universal.signed_d,
  SHIGURE.Universal.one_projective,
  SHIGURE.Universal.mapSingle,
  SHIGURE.Universal.vanishing,
  SHIGURE.Universal.third
]

end SHIGURE.AxiomAudit.Part4ProtocolTriangle

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolTriangle
