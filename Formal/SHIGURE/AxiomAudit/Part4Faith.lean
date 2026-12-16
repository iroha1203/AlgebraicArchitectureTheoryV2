import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.FaithApplication
import Formal.SHIGURE.Part4.Ariadne.FaithData
import Formal.SHIGURE.Part4.Ariadne.FaithDescent
import Formal.SHIGURE.Part4.Ariadne.FaithExample
import Formal.SHIGURE.Part4.Ariadne.FaithImage
import Formal.SHIGURE.Part4.Ariadne.FaithInclusion
import Formal.SHIGURE.Part4.Ariadne.FaithPoints
import Formal.SHIGURE.Part4.Ariadne.FaithTest

/-! # Kernel audit for the fixed subcategories of Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4Faith

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Repair.pointsEquiv,
  SHIGURE.Ariadne.Moved.pointsEquiv,
  SHIGURE.Ariadne.Repair.imageEquiv,
  SHIGURE.Ariadne.Moved.imageEquiv,
  SHIGURE.Ariadne.FixedShape.points,
  SHIGURE.Ariadne.FixedShape.points_faithful,
  SHIGURE.Ariadne.FixedShape.points_injective,
  SHIGURE.Ariadne.FixedShape.image,
  SHIGURE.Ariadne.FixedShape.image_injective,
  SHIGURE.Ariadne.FixedShape.image_faithful,
  SHIGURE.Ariadne.FixedShape.Compatible,
  SHIGURE.Ariadne.FixedShape.reference,
  SHIGURE.Ariadne.FixedShape.reference_spec,
  SHIGURE.Ariadne.FixedShape.atImage,
  SHIGURE.Ariadne.FixedShape.image_iff,
  SHIGURE.Ariadne.FixedShape.imageFunctor,
  SHIGURE.Ariadne.FixedShape.imageHomEquiv,
  SHIGURE.Ariadne.ReferenceExample.trivialCompletion,
  SHIGURE.Ariadne.ReferenceExample.compatible,
  SHIGURE.Ariadne.ReferenceExample.descended,
  SHIGURE.Ariadne.ReferenceExample.incompatible,
  SHIGURE.Ariadne.FixedShape.image_spec,
  SHIGURE.Ariadne.FixedShape.image_map,
  SHIGURE.Ariadne.FixedShape.compatible_of_completion,
  SHIGURE.Ariadne.FixedShape.compatible_iff_exists_reference,
  SHIGURE.Ariadne.FixedShape.imageIdentification,
  SHIGURE.Ariadne.FixedShape.imageIdentification_hom_app,
  SHIGURE.Ariadne.FixedShape.imageIdentification_inv_app,
  SHIGURE.Ariadne.Closed.index_injective,
  SHIGURE.Ariadne.Closed.points_inclusion,
  SHIGURE.Ariadne.Closed.image_inclusion,
  SHIGURE.Ariadne.Repair.compatible,
  SHIGURE.Ariadne.Moved.compatible,
  SHIGURE.Ariadne.FixedShape.atPoints,
  SHIGURE.Ariadne.FixedShape.points_iff,
  SHIGURE.Ariadne.FixedShape.pointsFunctor,
  SHIGURE.Ariadne.FixedShape.pointsHomEquiv,
  SHIGURE.Ariadne.ReferenceExample.impossible,
  SHIGURE.Ariadne.ThreeExample.points_target,
  SHIGURE.Ariadne.ThreeExample.image_target
]

end SHIGURE.AxiomAudit.Part4Faith

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Faith
