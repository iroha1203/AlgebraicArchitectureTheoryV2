import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalFactor
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalProjection
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalProjectionTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalQuotientTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalRaw
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalRepresentatives
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalUniversal
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalZero

/-! # Kernel audit for sheaf quotients and the square-zero projection -/

namespace SHIGURE.AxiomAudit.Part4SiteQuotient

/-- The Section 12.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Conormal.Ideals.descend,
  SHIGURE.Conormal.Ideals.descend_apply,
  SHIGURE.Conormal.Ideals.factor,
  SHIGURE.Conormal.Ideals.reduce_factor,
  SHIGURE.Conormal.Ideals.reduce_zero,
  SHIGURE.Conormal.Ideals.project_of_mem,
  SHIGURE.Conormal.Ideals.project_zero,
  SHIGURE.Conormal.Ideals.project_eq,
  SHIGURE.Conormal.Ideals.kills_square,
  SHIGURE.Conormal.Ideals.projection,
  SHIGURE.Conormal.Ideals.triangle,
  SHIGURE.Conormal.Ideals.triangle_apply,
  SHIGURE.Conormal.Ideals.projection_onto,
  SHIGURE.Conormal.Test.infinitesimal,
  SHIGURE.Conormal.Test.in_kernel,
  SHIGURE.Conormal.Test.nilpotent,
  SHIGURE.Conormal.Ideals.quotient,
  SHIGURE.Conormal.Ideals.isSheaf,
  SHIGURE.Conormal.Ideals.project,
  SHIGURE.Conormal.Ideals.locally_onto,
  SHIGURE.Conormal.Test.local_bot,
  SHIGURE.Conormal.Test.projected,
  SHIGURE.Conormal.Test.retained,
  SHIGURE.Conormal.Ideals.cut,
  SHIGURE.Conormal.Ideals.cut_mk,
  SHIGURE.Conormal.Ideals.raw,
  SHIGURE.Conormal.Ideals.reduce,
  SHIGURE.Conormal.Ideals.reduce_onto,
  SHIGURE.Conormal.Ideals.representative,
  SHIGURE.Conormal.Ideals.restrict_zero,
  SHIGURE.Conormal.Ideals.local_representatives,
  SHIGURE.Conormal.Ideals.lift,
  SHIGURE.Conormal.Ideals.project_lift,
  SHIGURE.Conormal.Ideals.unique,
  SHIGURE.Conormal.Ideals.square_zero
]

end SHIGURE.AxiomAudit.Part4SiteQuotient

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SiteQuotient
