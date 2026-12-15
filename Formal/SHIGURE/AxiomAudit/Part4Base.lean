import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseChain
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseDerived
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseInteger
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseModel
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseNatural
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseRow

/-! # Kernel audit for the derived base change comparison in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Base

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.lowerRowIso,
  SHIGURE.Transitivity.lowerAxisIso,
  SHIGURE.Transitivity.lowerComparison,
  SHIGURE.Transitivity.lowerComparison_quasiIso,
  SHIGURE.Transitivity.derivedBaseChange,
  SHIGURE.Transitivity.lowerCochainMap,
  SHIGURE.Transitivity.lowerCochainMap_spec,
  SHIGURE.Transitivity.lowerDerivedIso,
  SHIGURE.Transitivity.lowerComparison_not_injective,
  SHIGURE.Transitivity.lowerComparison_mod_two,
  SHIGURE.Transitivity.extendMapIso,
  SHIGURE.Transitivity.extendMapIso_hom_f,
  SHIGURE.Transitivity.baseAdditive,
  SHIGURE.Transitivity.baseChangeModel,
  SHIGURE.Transitivity.baseNormalize,
  SHIGURE.Transitivity.baseNormalize_quasiIso,
  SHIGURE.Transitivity.lower_tower,
  SHIGURE.Transitivity.lowerIso,
  SHIGURE.Transitivity.lowerIso_tmul,
  SHIGURE.Transitivity.lowerIso_natural,
  SHIGURE.Transitivity.Grid.row,
  SHIGURE.Transitivity.Grid.rowIso
]

end SHIGURE.AxiomAudit.Part4Base

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Base
