import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorAssemble
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDistribute
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProduct
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProductTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorShift

/-! # Kernel audit for cohomology of the product in Theorem 13.5 -/

namespace SHIGURE.AxiomAudit.Part4MilnorProduct

/-- The Theorem 13.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Milnor.assemble,
  SHIGURE.Milnor.read_assemble,
  SHIGURE.Milnor.read_surjective,
  SHIGURE.Milnor.read_injective,
  SHIGURE.Milnor.cohomology,
  SHIGURE.Milnor.coordinate,
  SHIGURE.Milnor.read,
  SHIGURE.Milnor.read_project,
  SHIGURE.Milnor.Test.ones,
  SHIGURE.Milnor.Test.zero_coordinate,
  SHIGURE.Milnor.Test.nonzero,
  SHIGURE.Milnor.productIso,
  SHIGURE.Milnor.read_shift,
  SHIGURE.Milnor.compatible_iff
]

end SHIGURE.AxiomAudit.Part4MilnorProduct

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MilnorProduct
