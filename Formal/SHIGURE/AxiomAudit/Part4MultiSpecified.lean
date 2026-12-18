import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiAugmentation
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiChange
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCoefficient
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDescend
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLine
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLower
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLowerTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairLine
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPointClass
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPointTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPointZero
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiProjection
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiRepresentative
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiScalar
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleLine

/-! # Kernel audit for the specified classes of Theorem 12.16 -/

namespace SHIGURE.AxiomAudit.Part4MultiSpecified

/-- The Theorem 12.16 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Mixed.pair_augmentation,
  SHIGURE.Mixed.pair_square,
  SHIGURE.Mixed.change,
  SHIGURE.Mixed.change_apply,
  SHIGURE.Mixed.transport,
  SHIGURE.Mixed.natural,
  SHIGURE.Mixed.TopLine.extension,
  SHIGURE.Mixed.TopLine.put,
  SHIGURE.Mixed.TopLine.square_extension,
  SHIGURE.Mixed.TopLine.include_put,
  SHIGURE.Mixed.TopLine.bijective,
  SHIGURE.Mixed.TopLine.smul_put,
  SHIGURE.Mixed.on_generators,
  SHIGURE.Mixed.point_ext,
  SHIGURE.Mixed.point_iff,
  SHIGURE.Mixed.TopLine,
  SHIGURE.Mixed.TopLine.ideal,
  SHIGURE.Mixed.TopLine.mem,
  SHIGURE.Mixed.TopLine.annihilate,
  SHIGURE.Mixed.TopLine.square,
  SHIGURE.Mixed.lower_pair,
  SHIGURE.Mixed.lower_triple,
  SHIGURE.Mixed.Test.pair_vanishes,
  SHIGURE.Mixed.Test.pair_survives,
  SHIGURE.Mixed.Test.triple_vanishes,
  SHIGURE.Mixed.Based.compare,
  SHIGURE.Mixed.Based.compare_specified,
  SHIGURE.Mixed.pairBase,
  SHIGURE.Mixed.pairLine,
  SHIGURE.Mixed.pair_scale,
  SHIGURE.Mixed.pairTop,
  SHIGURE.Mixed.pair_ideal,
  SHIGURE.Mixed.Based,
  SHIGURE.Mixed.Based.scalar,
  SHIGURE.Mixed.Based.specified,
  SHIGURE.Mixed.Based.specified_eq,
  SHIGURE.Mixed.Based.representative_class,
  SHIGURE.Mixed.Based.exists_point,
  SHIGURE.Mixed.Test.simple,
  SHIGURE.Mixed.Test.compatible,
  SHIGURE.Mixed.Test.coefficient_one,
  SHIGURE.Mixed.Based.specified_zero,
  SHIGURE.Mixed.Based.identifyExt,
  SHIGURE.Mixed.Based.identify_specified,
  SHIGURE.Mixed.TopLine.Lower,
  SHIGURE.Mixed.TopLine.project,
  SHIGURE.Mixed.TopLine.onto,
  SHIGURE.Mixed.TopLine.kernel,
  SHIGURE.Mixed.TopLine.square_zero,
  SHIGURE.Mixed.TopLine.project_eq,
  SHIGURE.Mixed.TopLine.base,
  SHIGURE.Mixed.TopLine.base_project,
  SHIGURE.Mixed.Based.morphism,
  SHIGURE.Mixed.Based.representative,
  SHIGURE.Mixed.Based.read_representative,
  SHIGURE.Mixed.TopLine.put_add,
  SHIGURE.Mixed.TopLine.scalar,
  SHIGURE.Mixed.TopLine.scalar_value,
  SHIGURE.Mixed.tripleBase,
  SHIGURE.Mixed.tripleLine,
  SHIGURE.Mixed.triple_scale,
  SHIGURE.Mixed.tripleTop,
  SHIGURE.Mixed.triple_ideal
]

end SHIGURE.AxiomAudit.Part4MultiSpecified

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MultiSpecified
