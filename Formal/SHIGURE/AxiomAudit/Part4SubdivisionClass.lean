import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassCycles
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassDescent
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassNaturality
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassObstruction
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassOne
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassTwo
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassZero

/-! # Kernel audit for the quotient groups of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionClass

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.edgeCycle,
  SHIGURE.Ariadne.Subdivision.Factor.faceCycle,
  SHIGURE.Ariadne.Subdivision.Factor.liftCycle,
  SHIGURE.Ariadne.Subdivision.Factor.edgeCycle_lift,
  SHIGURE.Ariadne.Subdivision.descend,
  SHIGURE.Ariadne.Subdivision.descend_cls,
  SHIGURE.Ariadne.Subdivision.Factor.lost_cycle,
  SHIGURE.Ariadne.Subdivision.Factor.oneEquiv_inc,
  SHIGURE.Ariadne.Subdivision.Factor.twoEquiv_inc,
  SHIGURE.Ariadne.Subdivision.Factor.project_cycle,
  SHIGURE.Ariadne.Subdivision.Factor.project_obstruction,
  SHIGURE.Ariadne.Subdivision.Factor.obstruction_repair,
  SHIGURE.Ariadne.Subdivision.Factor.oneEquiv,
  SHIGURE.Ariadne.Subdivision.Factor.oneEquiv_class1,
  SHIGURE.Ariadne.Subdivision.Factor.faceCycle_surjective,
  SHIGURE.Ariadne.Subdivision.Factor.faceCycle_exact,
  SHIGURE.Ariadne.Subdivision.Factor.twoEquiv,
  SHIGURE.Ariadne.Subdivision.Factor.twoEquiv_class2,
  SHIGURE.Ariadne.Subdivision.Factor.mem_zero_iff,
  SHIGURE.Ariadne.Subdivision.Factor.zeroEquiv,
  SHIGURE.Ariadne.Subdivision.Factor.zeroEquiv_val,
  SHIGURE.Ariadne.Subdivision.Factor.zeroEquiv_inc0
]

end SHIGURE.AxiomAudit.Part4SubdivisionClass

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionClass
