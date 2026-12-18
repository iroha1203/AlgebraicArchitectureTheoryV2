import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBiMap
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBilinear
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBinary
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairCorrection
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairExample
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairFailure
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairTangents

/-! # Kernel audit for the binary obstruction of Theorem 12.16 -/

namespace SHIGURE.AxiomAudit.Part4MultiBinary

/-- The Theorem 12.16 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Mixed.binary_add_left,
  SHIGURE.Mixed.binary_smul_left,
  SHIGURE.Mixed.binary_add_right,
  SHIGURE.Mixed.binary_smul_right,
  SHIGURE.Mixed.binaryMap,
  SHIGURE.Mixed.binaryMap_apply,
  SHIGURE.Mixed.mixed,
  SHIGURE.Mixed.mixed_apply,
  SHIGURE.Mixed.mixed_swap,
  SHIGURE.Mixed.binary,
  SHIGURE.Mixed.binary_apply,
  SHIGURE.Mixed.binary_multiple,
  SHIGURE.Mixed.binary_square,
  SHIGURE.Mixed.binary_class,
  SHIGURE.Mixed.binary_swap,
  SHIGURE.Mixed.tangent_zero,
  SHIGURE.Mixed.binary_value,
  SHIGURE.Mixed.binary_exists,
  SHIGURE.Mixed.binaryPoint,
  SHIGURE.Mixed.binary_point,
  SHIGURE.Mixed.pair_correction,
  SHIGURE.Mixed.pair_value,
  SHIGURE.Mixed.pair_point_iff,
  SHIGURE.Mixed.Test.PairPoint.First,
  SHIGURE.Mixed.Test.PairPoint.pointAlgebra,
  SHIGURE.Mixed.Test.PairPoint.tower,
  SHIGURE.Mixed.Test.PairPoint.present,
  SHIGURE.Mixed.Test.PairPoint.onto,
  SHIGURE.Mixed.Test.PairPoint.coords,
  SHIGURE.Mixed.Test.PairPoint.coord,
  SHIGURE.Mixed.Test.PairPoint.at_origin,
  SHIGURE.Mixed.Test.PairPoint.product_zero,
  SHIGURE.Mixed.Test.PairPoint.nonzero,
  SHIGURE.Mixed.Test.PairPoint.possible,
  SHIGURE.Mixed.mixed_zero,
  SHIGURE.Mixed.pair_exists,
  SHIGURE.Mixed.pair_lift,
  SHIGURE.Mixed.lift_coordinates,
  SHIGURE.Mixed.Test.PairPoint.directions
]

end SHIGURE.AxiomAudit.Part4MultiBinary

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MultiBinary
