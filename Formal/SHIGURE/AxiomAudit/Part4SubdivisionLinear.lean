import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearBlock
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearCollapse
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearScalars
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearScope
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLinearTransport

/-! # Kernel audit for the linear subdivision block of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionLinear

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.freeColumns,
  SHIGURE.Ariadne.Subdivision.Factor.freeColumns_lift,
  SHIGURE.Ariadne.Subdivision.Factor.freeColumns_surjective,
  SHIGURE.Ariadne.Subdivision.Factor.block_eq,
  SHIGURE.Ariadne.Subdivision.Factor.block_range,
  SHIGURE.Ariadne.Subdivision.Factor.collapse_smul,
  SHIGURE.Ariadne.Subdivision.Factor.contractEdges,
  SHIGURE.Ariadne.Subdivision.Factor.faceLine,
  SHIGURE.Ariadne.Subdivision.Factor.contract_square,
  SHIGURE.Ariadne.Subdivision.Factor.lost_column,
  SHIGURE.Ariadne.Subdivision.loop_column,
  SHIGURE.Ariadne.Subdivision.Factor.leftEquiv,
  SHIGURE.Ariadne.Subdivision.Factor.scalars,
  SHIGURE.Ariadne.Subdivision.Factor.middleLine,
  SHIGURE.Ariadne.Subdivision.Factor.finite,
  SHIGURE.Ariadne.Subdivision.Factor.contract_scope,
  SHIGURE.Ariadne.Subdivision.Factor.image_scope,
  SHIGURE.Ariadne.Subdivision.Factor.left_smul,
  SHIGURE.Ariadne.Subdivision.Factor.right_smul,
  SHIGURE.Ariadne.Subdivision.Factor.linear
]

end SHIGURE.AxiomAudit.Part4SubdivisionLinear

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionLinear
