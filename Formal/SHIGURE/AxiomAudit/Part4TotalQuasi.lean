import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalAugment
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalBicomplex
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalComplex
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalData
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalDiff
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalExact
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalExactTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalLow
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalMap
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalPositive
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalQuasi
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalQuasiTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalReduce
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalRemove
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalSign
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalSquare
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalTerms
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalZero

/-! # Kernel audit for totalization and exact augmented rows in Section 12.4 -/

namespace SHIGURE.AxiomAudit.Part4TotalQuasi

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Totalization.Grid.column,
  SHIGURE.Totalization.Grid.across,
  SHIGURE.Totalization.Grid.toBicomplex,
  SHIGURE.Totalization.Grid.horizontal,
  SHIGURE.Totalization.Grid.vertical,
  SHIGURE.Totalization.Grid.ofBicomplex,
  SHIGURE.Totalization.Grid.of_to,
  SHIGURE.Totalization.Grid.toOfIso,
  SHIGURE.Totalization.Augmentation,
  SHIGURE.Totalization.Augmentation.insert,
  SHIGURE.Totalization.Augmentation.insert_zero,
  SHIGURE.Totalization.Augmentation.insert_succ,
  SHIGURE.Totalization.Grid.total,
  SHIGURE.Totalization.Grid.total_d,
  SHIGURE.Totalization.Grid.diff_zero,
  SHIGURE.Totalization.Grid.diff_one,
  SHIGURE.Totalization.Grid,
  SHIGURE.Totalization.Grid.diag,
  SHIGURE.Totalization.Grid.top,
  SHIGURE.Totalization.Grid.signed,
  SHIGURE.Totalization.Grid.rest,
  SHIGURE.Totalization.Grid.split,
  SHIGURE.Totalization.Grid.diff,
  SHIGURE.Totalization.Grid.sign,
  SHIGURE.Totalization.Grid.diff_top,
  SHIGURE.Totalization.Grid.diff_rest,
  SHIGURE.Totalization.Augmentation.Exact,
  SHIGURE.Totalization.Augmentation.first_closed,
  SHIGURE.Totalization.Augmentation.last,
  SHIGURE.Totalization.Test.horizontal,
  SHIGURE.Totalization.Test.stripes,
  SHIGURE.Totalization.Test.internal,
  SHIGURE.Totalization.Test.augment,
  SHIGURE.Totalization.Test.good,
  SHIGURE.Totalization.Test.bad,
  SHIGURE.Totalization.Augmentation.face,
  SHIGURE.Totalization.Augmentation.equation,
  SHIGURE.Totalization.Augmentation.commute,
  SHIGURE.Totalization.Augmentation.comparison,
  SHIGURE.Totalization.Augmentation.comparison_apply,
  SHIGURE.Totalization.Augmentation.injective,
  SHIGURE.Totalization.Augmentation.surjective,
  SHIGURE.Totalization.Augmentation.quasi,
  SHIGURE.Totalization.Test.comparison_quasi,
  SHIGURE.Totalization.Test.unit_face,
  SHIGURE.Totalization.Test.solved,
  SHIGURE.Totalization.Test.obstructed,
  SHIGURE.Totalization.Augmentation.reduce,
  SHIGURE.Totalization.Grid.remainder,
  SHIGURE.Totalization.Augmentation.remove,
  SHIGURE.Totalization.Grid.signed_twice,
  SHIGURE.Totalization.Grid.cancel,
  SHIGURE.Totalization.Grid.signed_zero,
  SHIGURE.Totalization.Grid.diff_split,
  SHIGURE.Totalization.Grid.twice,
  SHIGURE.Totalization.Grid.first_diff,
  SHIGURE.Totalization.Grid.first,
  SHIGURE.Totalization.Grid.first_top,
  SHIGURE.Totalization.Grid.first_rest,
  SHIGURE.Totalization.Grid.rest_injective,
  SHIGURE.Totalization.Grid.decompose,
  SHIGURE.Totalization.Grid.split_eq,
  SHIGURE.Totalization.Test.line,
  SHIGURE.Totalization.Test.square,
  SHIGURE.Totalization.Test.middle,
  SHIGURE.Totalization.Test.wrong,
  SHIGURE.Totalization.Augmentation.zero_iso
]

end SHIGURE.AxiomAudit.Part4TotalQuasi

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TotalQuasi
