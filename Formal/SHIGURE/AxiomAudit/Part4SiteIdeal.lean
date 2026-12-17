import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalClosure
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalGenerated
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalGenerators
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSheaf
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSquare
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSums
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalTest
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalTrivial

/-! # Kernel audit for locally generated ideals and their squares -/

namespace SHIGURE.AxiomAudit.Part4SiteIdeal

/-- The Section 12.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Conormal.Ideals.localIdeal,
  SHIGURE.Conormal.Ideals.close,
  SHIGURE.Conormal.Ideals.close_iff,
  SHIGURE.Conormal.Ideals.le_close,
  SHIGURE.Conormal.Residuals.generated,
  SHIGURE.Conormal.Residuals.contains,
  SHIGURE.Conormal.Residuals.minimal,
  SHIGURE.Conormal.Residuals.sheaf,
  SHIGURE.Conormal.Residuals.square_sheaf,
  SHIGURE.Conormal.Residuals.inclusion,
  SHIGURE.Conormal.Residuals,
  SHIGURE.Conormal.Ideals,
  SHIGURE.Conormal.Residuals.span,
  SHIGURE.Conormal.Ideals.sections,
  SHIGURE.Conormal.Ideals.locus,
  SHIGURE.Conormal.Ideals.locus_iff,
  SHIGURE.Conormal.Ideals.Local,
  SHIGURE.Conormal.Ideals.sheaf_iff,
  SHIGURE.Conormal.Ideals.close_sheaf,
  SHIGURE.Conormal.Ideals.close_local,
  SHIGURE.Conormal.Ideals.least,
  SHIGURE.Conormal.Ideals.products,
  SHIGURE.Conormal.Ideals.square,
  SHIGURE.Conormal.Ideals.product_mem,
  SHIGURE.Conormal.Ideals.square_le,
  SHIGURE.Conormal.mem_span_iff_list_sum,
  SHIGURE.Conormal.mem_square_iff_list_sum,
  SHIGURE.Conormal.Ideals.mem_close_iff_exists_cover,
  SHIGURE.Conormal.Residuals.mem_generated_iff,
  SHIGURE.Conormal.Ideals.mem_square_iff,
  SHIGURE.Conormal.Test.ring,
  SHIGURE.Conormal.Test.two,
  SHIGURE.Conormal.Test.point,
  SHIGURE.Conormal.Test.detected,
  SHIGURE.Conormal.Test.killed,
  SHIGURE.Conormal.Test.local_span,
  SHIGURE.Conormal.Test.not_local_span,
  SHIGURE.Conormal.Ideals.close_bot
]

end SHIGURE.AxiomAudit.Part4SiteIdeal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SiteIdeal
