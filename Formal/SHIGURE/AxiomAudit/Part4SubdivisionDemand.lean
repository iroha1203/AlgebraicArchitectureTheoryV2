import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandAvailable
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandQuotient
import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandSlot

/-! # Kernel audit for the demand and candidates of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionDemand

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.candidate_range,
  SHIGURE.Ariadne.Subdivision.Factor.quotient_available,
  SHIGURE.Ariadne.Subdivision.Factor.test_iff,
  SHIGURE.Ariadne.Subdivision.split_demand,
  SHIGURE.Ariadne.Subdivision.Factor.quotientLine,
  SHIGURE.Ariadne.Subdivision.Factor.quotient_project,
  SHIGURE.Ariadne.Subdivision.Factor.quotient_demand,
  SHIGURE.Ariadne.Subdivision.Factor.contract_slot,
  SHIGURE.Ariadne.Subdivision.Factor.face_contribution,
  SHIGURE.Ariadne.Subdivision.Factor.quotient_candidate
]

end SHIGURE.AxiomAudit.Part4SubdivisionDemand

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionDemand
