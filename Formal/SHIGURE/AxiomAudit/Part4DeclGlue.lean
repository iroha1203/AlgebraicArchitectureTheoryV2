import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueChoice
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueConditions
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueEffective
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueExample
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueLocal
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueMaps
import Formal.SHIGURE.Part4.DoubleDescent.DeclGluePatch
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueRecovered
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueRestricted
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueTransport

/-! # Kernel audit for object descent and supported tests in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4DeclGlue

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DeclFields.carriers,
  SHIGURE.DeclFields.identify,
  SHIGURE.DeclFields.toChosen,
  SHIGURE.DeclFields.global,
  SHIGURE.DeclFields.identify_comp,
  SHIGURE.DeclFields.Condition,
  SHIGURE.DeclFields.accepts,
  SHIGURE.DeclFields.acceptsLocally,
  SHIGURE.DeclFields.effective,
  SHIGURE.DeclFields.isEquivalence,
  SHIGURE.DeclFields.effective_app,
  SHIGURE.DeclFields.Example.conjugation,
  SHIGURE.DeclFields.Example.here,
  SHIGURE.DeclFields.Example.generator,
  SHIGURE.DeclFields.Example.operation,
  SHIGURE.DeclFields.Example.fixes,
  SHIGURE.DeclFields.Example.together,
  SHIGURE.DeclFields.Example.fixes_contrast,
  SHIGURE.DeclFields.Example.local_contrast,
  SHIGURE.DeclFields.accepts_of_iso,
  SHIGURE.DeclFields.locally_of_iso,
  SHIGURE.DeclFields.test_iff_of_iso,
  SHIGURE.DeclFields.accepts_iff,
  SHIGURE.DeclFields.accepts_iff_of_iso,
  SHIGURE.DeclFields.globalMap,
  SHIGURE.DeclFields.globalMap_app,
  SHIGURE.DeclFields.globalMap_unique,
  SHIGURE.DeclFields.globalMap_isIso_iff,
  SHIGURE.DeclFields.patch,
  SHIGURE.DeclFields.Example.glued_contrast,
  SHIGURE.DeclFields.Example.glued_not_isIso,
  SHIGURE.DeclFields.checkedComparison,
  SHIGURE.DeclFields.checkedComparison_map,
  SHIGURE.DeclFields.checkedEquivalence,
  SHIGURE.DeclFields.global_iff,
  SHIGURE.DeclFields.checkedGlobal,
  SHIGURE.DeclFields.checkedEffective,
  SHIGURE.DeclFields.Transport
]

end SHIGURE.AxiomAudit.Part4DeclGlue

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4DeclGlue
