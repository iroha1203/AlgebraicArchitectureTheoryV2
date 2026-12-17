import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowAugment
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowData
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowDelta
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowExact
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowExtend
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowRead
import Formal.SHIGURE.Part4.DeformationsObstructions.CellRowTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeBefore
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeContract
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeData
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeFaces
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeFirst
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeInsert
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeLinear
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeLowerTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSum
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSupport
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeZero

/-! # Kernel audit for contraction and exactness of the augmented rows in Section 12.4 -/

namespace SHIGURE.AxiomAudit.Part4CechCone

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Cech.augment,
  SHIGURE.Cech.Coordinates.read_augment,
  SHIGURE.Cech.Coordinates.injective,
  SHIGURE.Cech.Coordinates,
  SHIGURE.Cech.Coordinates.piece_component,
  SHIGURE.Cech.Coordinates.read_delta,
  SHIGURE.Cech.Coordinates.delta_augment,
  SHIGURE.Cech.Coordinates.closed,
  SHIGURE.Cech.Coordinates.glue,
  SHIGURE.Cech.Coordinates.positive,
  SHIGURE.Cech.Coordinates.cut_surjective,
  SHIGURE.Cech.Coordinates.piece_res_face,
  SHIGURE.Cech.Coordinates.read,
  SHIGURE.Cech.Coordinates.assemble,
  SHIGURE.Cech.Coordinates.read_assemble,
  SHIGURE.Cech.Coordinates.determine,
  SHIGURE.Cech.Coordinates.read_zero,
  SHIGURE.Cech.Test.singleton,
  SHIGURE.Cech.Test.cuts,
  SHIGURE.Cech.Test.model,
  SHIGURE.Cech.Test.different,
  SHIGURE.Cech.Cone.along_tail,
  SHIGURE.Cech.Cone.before,
  SHIGURE.Cech.Cone.contract,
  SHIGURE.Cech.Cone.lower_zero,
  SHIGURE.Cech.Cone.primitive,
  SHIGURE.Cech.Cone.Row,
  SHIGURE.Cech.Cone.d,
  SHIGURE.Cech.Cone.lower,
  SHIGURE.Cech.Cone.lower_of_lt,
  SHIGURE.Cech.Cone.lower_of_eq,
  SHIGURE.Cech.Cone.row_eq,
  SHIGURE.Cech.Cone.before_face,
  SHIGURE.Cech.Cone.exchange,
  SHIGURE.Cech.Cone.room,
  SHIGURE.Cech.Cone.restore,
  SHIGURE.Cech.Cone.retained,
  SHIGURE.Cech.Cone.first,
  SHIGURE.Cech.Cone.prepend,
  SHIGURE.Cech.Cone.head,
  SHIGURE.Cech.Cone.tail,
  SHIGURE.Cech.Cone.drop,
  SHIGURE.Cech.Cone.lower_add,
  SHIGURE.Cech.Cone.base_add,
  SHIGURE.Cech.Cone.constant_of_closed,
  SHIGURE.Cech.Cone.Test.unitEdge,
  SHIGURE.Cech.Cone.Test.correction,
  SHIGURE.Cech.Cone.Test.orientation,
  SHIGURE.Cech.Cone.d_apply,
  SHIGURE.Cech.Cone.split,
  SHIGURE.Cech.Cone.d_zero,
  SHIGURE.Cech.Cone.Supported,
  SHIGURE.Cech.Cone.Supported.face,
  SHIGURE.Cech.Cone.Supported.extend,
  SHIGURE.Cech.Cone.least,
  SHIGURE.Cech.Cone.cases_first,
  SHIGURE.Cech.Cone.Test.available,
  SHIGURE.Cech.Cone.Test.absent,
  SHIGURE.Cech.Cone.Test.grow,
  SHIGURE.Cech.Cone.Test.full,
  SHIGURE.Cech.Cone.base,
  SHIGURE.Cech.Cone.constant,
  SHIGURE.Cech.Cone.base_constant,
  SHIGURE.Cech.Cone.contract_zero
]

end SHIGURE.AxiomAudit.Part4CechCone

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4CechCone
