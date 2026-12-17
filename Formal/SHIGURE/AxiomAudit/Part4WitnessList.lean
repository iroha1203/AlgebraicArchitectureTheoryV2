import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.WitnessListData
import Formal.SHIGURE.Part4.Ariadne.WitnessListExample
import Formal.SHIGURE.Part4.Ariadne.WitnessListFinite
import Formal.SHIGURE.Part4.Ariadne.WitnessListGlobal
import Formal.SHIGURE.Part4.Ariadne.WitnessListInput
import Formal.SHIGURE.Part4.Ariadne.WitnessListMinimal
import Formal.SHIGURE.Part4.Ariadne.WitnessListRepair
import Formal.SHIGURE.Part4.Ariadne.WitnessListSupports
import Formal.SHIGURE.Part4.Ariadne.WitnessListTests

/-! # Kernel audit for finite witness enumeration in Theorem 11.8 -/

namespace SHIGURE.AxiomAudit.Part4WitnessList

/-- The Section 11.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.WitnessList.scopes,
  SHIGURE.Ariadne.WitnessList.vectors,
  SHIGURE.Ariadne.WitnessList.mark,
  SHIGURE.Ariadne.WitnessList.supports,
  SHIGURE.Ariadne.WitnessList.passing,
  SHIGURE.Ariadne.WitnessList.minimal,
  SHIGURE.Ariadne.ReferenceExample.passing_pair,
  SHIGURE.Ariadne.WitnessList.dual_finite,
  SHIGURE.Ariadne.WitnessList.dualList,
  SHIGURE.Ariadne.WitnessList.candidateList,
  SHIGURE.Ariadne.WitnessList.objects,
  SHIGURE.Ariadne.WitnessList.arrows,
  SHIGURE.Ariadne.WitnessList.direct,
  SHIGURE.Ariadne.WitnessList.indices,
  SHIGURE.Ariadne.WitnessList.lists,
  SHIGURE.Ariadne.WitnessList.lists_spec,
  SHIGURE.Ariadne.WitnessList.mem_minimal,
  SHIGURE.Ariadne.WitnessList.permitted,
  SHIGURE.Ariadne.WitnessList.mem_permitted,
  SHIGURE.Ariadne.WitnessList.supports_eq,
  SHIGURE.Ariadne.WitnessList.mem_passing,
  SHIGURE.Ariadne.WitnessList.mem_scopes,
  SHIGURE.Ariadne.WitnessList.covers,
  SHIGURE.Ariadne.WitnessList.mem_vectors,
  SHIGURE.Ariadne.WitnessList.mark_eq
]

end SHIGURE.AxiomAudit.Part4WitnessList

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4WitnessList
