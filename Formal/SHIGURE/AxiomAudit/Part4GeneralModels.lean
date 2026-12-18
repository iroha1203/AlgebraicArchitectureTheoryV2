import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralDiagram
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralGlobal
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralNegativeTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralOrder
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralParallelTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralReading
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralRecoveryTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.GeneralValid

/-! # Kernel audit for arbitrary filtered shapes in Theorems 13.2 and 13.3 -/

namespace SHIGURE.AxiomAudit.Part4GeneralModels

/-- The Theorem 13.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Fragments.General.Inclusions,
  SHIGURE.Fragments.General.pieces,
  SHIGURE.Fragments.General.models,
  SHIGURE.Fragments.General.canonical,
  SHIGURE.Fragments.General.parallel,
  SHIGURE.Fragments.General.Reading.global,
  SHIGURE.Fragments.General.Reading.global_at,
  SHIGURE.Fragments.General.Reading.only,
  SHIGURE.Fragments.General.Reading.exists_solution,
  SHIGURE.Fragments.General.universal,
  SHIGURE.Fragments.General.iso,
  SHIGURE.Fragments.General.iso_at,
  SHIGURE.Fragments.General.Test.no_inclusions,
  SHIGURE.Fragments.General.reach,
  SHIGURE.Fragments.General.directed,
  SHIGURE.Fragments.General.ordered,
  SHIGURE.Fragments.General.Test.Index,
  SHIGURE.Fragments.General.Test.filtered,
  SHIGURE.Fragments.General.Test.alternatives,
  SHIGURE.Fragments.General.Test.excluded,
  SHIGURE.Fragments.General.Reading,
  SHIGURE.Fragments.General.Reading.cone,
  SHIGURE.Fragments.General.Test.cover,
  SHIGURE.Fragments.General.Test.indexCategory,
  SHIGURE.Fragments.General.Test.all,
  SHIGURE.Fragments.General.Test.readings,
  SHIGURE.Fragments.General.Test.identity,
  SHIGURE.Fragments.General.valid_iff,
  SHIGURE.Fragments.General.lift_valid
]

end SHIGURE.AxiomAudit.Part4GeneralModels

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4GeneralModels
