import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldClass
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldData
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldImages
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldMap
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldSequence
import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerCharacters
import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerData
import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerExponent
import Formal.SHIGURE.Part4.Ariadne.FreezeIntegerSequence
import Formal.SHIGURE.Part4.Ariadne.FreezeParameterAut
import Formal.SHIGURE.Part4.Ariadne.FreezeParameterImage
import Formal.SHIGURE.Part4.Ariadne.FreezeSupportData
import Formal.SHIGURE.Part4.Ariadne.FreezeSupportDual
import Formal.SHIGURE.Part4.Ariadne.FreezeSupportFinite
import Formal.SHIGURE.Part4.Ariadne.FreezeSupportKernel

/-! # Kernel audit for the two coefficient systems and frozen coordinates in Theorem 11.23 -/

namespace SHIGURE.AxiomAudit.Part4FreezeScopes

/-- The Section 11.11 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Freeze.cycleD,
  SHIGURE.Ariadne.Freeze.cokernel,
  SHIGURE.Ariadne.Freeze.classes,
  SHIGURE.Ariadne.Freeze.readClasses,
  SHIGURE.Ariadne.Freeze.fieldWhole,
  SHIGURE.Ariadne.Freeze.fieldSmaller,
  SHIGURE.Ariadne.Freeze.edges,
  SHIGURE.Ariadne.Freeze.vertices,
  SHIGURE.Ariadne.Freeze.vertexD,
  SHIGURE.Ariadne.Freeze.edgeD,
  SHIGURE.Ariadne.Freeze.includeEdges,
  SHIGURE.Ariadne.Freeze.faceD_apply,
  SHIGURE.Ariadne.Freeze.includeVertices,
  SHIGURE.Ariadne.Freeze.vertexD_comp_includeVertices,
  SHIGURE.Ariadne.Freeze.edgeD_comp_includeEdges,
  SHIGURE.Ariadne.Freeze.edgeD_comp_vertexD,
  SHIGURE.Ariadne.Freeze.field_images,
  SHIGURE.Ariadne.Freeze.includeClasses,
  SHIGURE.Ariadne.Freeze.includeClasses_apply,
  SHIGURE.Ariadne.Freeze.includeClasses_injective,
  SHIGURE.Ariadne.Freeze.field_square,
  SHIGURE.Ariadne.Freeze.fieldLoss,
  SHIGURE.Ariadne.Freeze.fieldInto,
  SHIGURE.Ariadne.Freeze.field_sequence,
  SHIGURE.Ariadne.Freeze.fieldLostDual,
  SHIGURE.Ariadne.Freeze.integerCharacters,
  SHIGURE.Ariadne.Freeze.intoCharacters,
  SHIGURE.Ariadne.Freeze.restriction_exact,
  SHIGURE.Ariadne.Freeze.whole,
  SHIGURE.Ariadne.Freeze.smaller,
  SHIGURE.Ariadne.Freeze.integral_square,
  SHIGURE.Ariadne.Freeze.edge_exponent,
  SHIGURE.Ariadne.Freeze.face_exponent,
  SHIGURE.Ariadne.Freeze.class_exponent,
  SHIGURE.Ariadne.Freeze.integral_images,
  SHIGURE.Ariadne.Freeze.integralLoss,
  SHIGURE.Ariadne.Freeze.integralInto,
  SHIGURE.Ariadne.Freeze.integral_sequence,
  SHIGURE.Ariadne.Freeze.integralLostDual,
  SHIGURE.Ariadne.Freeze.unchanged,
  SHIGURE.Ariadne.Freeze.unchanged_apply,
  SHIGURE.Ariadne.Freeze.aut_zero,
  SHIGURE.Ariadne.Freeze.observed,
  SHIGURE.Ariadne.Freeze.observed_kernel,
  SHIGURE.Ariadne.Freeze.parameters,
  SHIGURE.Ariadne.Freeze.parameters_apply,
  SHIGURE.Ariadne.Freeze.retain,
  SHIGURE.Ariadne.Freeze.retain_apply,
  SHIGURE.Ariadne.Freeze.frozen,
  SHIGURE.Ariadne.Freeze.mem_frozen,
  SHIGURE.Ariadne.Freeze.retain_twice,
  SHIGURE.Ariadne.Freeze.character_support,
  SHIGURE.Ariadne.Freeze.linear_support,
  SHIGURE.Ariadne.Freeze.sum_retain_singleton,
  SHIGURE.Ariadne.Freeze.annihilates_allowed_iff_singleton,
  SHIGURE.Ariadne.Freeze.retain_zero,
  SHIGURE.Ariadne.Freeze.reads_frozen
]

end SHIGURE.AxiomAudit.Part4FreezeScopes

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FreezeScopes
