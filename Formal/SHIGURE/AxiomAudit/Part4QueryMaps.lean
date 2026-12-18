import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryCheck
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryCut
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryImage
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryImageCoverage
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryImageTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryJoined
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMapIff
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryProfile
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryProfileTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryProfileValue

/-! # Kernel audit for maps and finite support from query records in Section 13.1 -/

namespace SHIGURE.AxiomAudit.Part4QueryMaps

/-- The Section 13.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Queries.Checks,
  SHIGURE.Queries.cutImages,
  SHIGURE.Queries.checks_cut,
  SHIGURE.Queries.State,
  SHIGURE.Queries.Target,
  SHIGURE.Queries.Images,
  SHIGURE.Queries.showsTuple,
  SHIGURE.Queries.showsValue,
  SHIGURE.Queries.finite_states,
  SHIGURE.Queries.Test.ids,
  SHIGURE.Queries.Test.recorded,
  SHIGURE.Queries.Test.changed,
  SHIGURE.Queries.Test.valid,
  SHIGURE.Queries.Test.invalid,
  SHIGURE.Queries.joined,
  SHIGURE.Queries.joined_value,
  SHIGURE.Queries.joined_tuple,
  SHIGURE.Queries.arrow,
  SHIGURE.Queries.arrow_at,
  SHIGURE.Queries.unique_arrow,
  SHIGURE.Queries.cut_eq,
  SHIGURE.Queries.checks_iff,
  SHIGURE.Queries.Profile.fits,
  SHIGURE.Queries.Profile.fits_iff,
  SHIGURE.Queries.Profile.finite_iff,
  SHIGURE.Queries.Profile.Test.interval,
  SHIGURE.Queries.Profile.Test.bits,
  SHIGURE.Queries.Profile.Test.bits_read,
  SHIGURE.Queries.Profile.Test.spike,
  SHIGURE.Queries.Profile.Test.no_profile,
  SHIGURE.Queries.quantity_finite_iff
]

end SHIGURE.AxiomAudit.Part4QueryMaps

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4QueryMaps
