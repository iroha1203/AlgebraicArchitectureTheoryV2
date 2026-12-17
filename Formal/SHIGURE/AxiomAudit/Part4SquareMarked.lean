import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareHIso
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareHTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareHValue
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedData
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedResult
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedSemantic
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareMarkedValue
import Formal.SHIGURE.Part4.DeformationsObstructions.SquarePrimitive
import Formal.SHIGURE.Part4.DeformationsObstructions.SquareSum

/-! # Kernel audit for the signed class of the directed four-cycle -/

namespace SHIGURE.AxiomAudit.Part4SquareMarked

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Rotation.Square.value_bijective,
  SHIGURE.Rotation.Square.signed,
  SHIGURE.Rotation.Square.signed_class,
  SHIGURE.Rotation.Square.Test.lastUnit,
  SHIGURE.Rotation.Square.Test.closing_sign,
  SHIGURE.Rotation.Square.class_iff,
  SHIGURE.Rotation.Square.value,
  SHIGURE.Rotation.Square.value_class,
  SHIGURE.Rotation.Square.value_add,
  SHIGURE.Rotation.Square.lifts,
  SHIGURE.Rotation.Square.normalized,
  SHIGURE.Rotation.Square.read_difference,
  SHIGURE.Rotation.Square.nonzero_classes,
  SHIGURE.Rotation.Square.semanticSigned,
  SHIGURE.Rotation.Square.semantic_value,
  SHIGURE.Rotation.Square.localState_value,
  SHIGURE.Rotation.Square.Test.disappears,
  SHIGURE.Rotation.Square.Test.persists,
  SHIGURE.Rotation.Square.four_values,
  SHIGURE.Rotation.Square.equation_value,
  SHIGURE.Rotation.Square.partials,
  SHIGURE.Rotation.Square.primitive,
  SHIGURE.Rotation.Square.exact_tuple,
  SHIGURE.Rotation.Square.total,
  SHIGURE.Rotation.Square.total_apply,
  SHIGURE.Rotation.Square.total_delta,
  SHIGURE.Rotation.Square.total_onto
]

end SHIGURE.AxiomAudit.Part4SquareMarked

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SquareMarked
