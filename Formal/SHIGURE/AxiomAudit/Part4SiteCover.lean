import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCochains
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCompatible
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteComplex
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteComplexTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteDelete
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteDifference
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteEntries
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteGlue
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLow
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteNerve
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteNerveTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SitePair
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteReindex
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteSquare

/-! # Kernel audit for the ordered fiber products and cochains on a site -/

namespace SHIGURE.AxiomAudit.Part4SiteCover

/-- The Section 12.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.SiteCech.Cochains,
  SHIGURE.SiteCech.component,
  SHIGURE.SiteCech.delta,
  SHIGURE.SiteCech.delta_apply,
  SHIGURE.SiteCech.arrows,
  SHIGURE.SiteCech.matching,
  SHIGURE.SiteCech.localize,
  SHIGURE.SiteCech.local_closed,
  SHIGURE.SiteCech.complex,
  SHIGURE.SiteCech.complex_d,
  SHIGURE.SiteCech.H,
  SHIGURE.SiteCech.cycles,
  SHIGURE.SiteCech.cycles_val,
  SHIGURE.SiteCech.classOf,
  SHIGURE.SiteCech.classOf_surjective,
  SHIGURE.SiteCech.classOf_zero,
  SHIGURE.SiteCech.zeroEquiv,
  SHIGURE.SiteCech.Test.integerFunctions,
  SHIGURE.SiteCech.Test.sheet,
  SHIGURE.SiteCech.Test.sheet_closed_iff,
  SHIGURE.SiteCech.Test.mark,
  SHIGURE.SiteCech.Test.mark_not_closed,
  SHIGURE.SiteCech.Test.mark_class_zero,
  SHIGURE.SiteCech.Nerve.face,
  SHIGURE.SiteCech.Nerve.omitAt,
  SHIGURE.SiteCech.Nerve.omitAt_proj,
  SHIGURE.SiteCech.Nerve.twice,
  SHIGURE.SiteCech.component_encode,
  SHIGURE.SiteCech.difference,
  SHIGURE.SiteCech.agree,
  SHIGURE.SiteCech.Entries,
  SHIGURE.SiteCech.encode,
  SHIGURE.SiteCech.decode,
  SHIGURE.SiteCech.decode_encode,
  SHIGURE.SiteCech.encode_decode,
  SHIGURE.SiteCech.matchingEquiv,
  SHIGURE.SiteCech.global,
  SHIGURE.SiteCech.global_apply,
  SHIGURE.SiteCech.glue,
  SHIGURE.SiteCech.separated,
  SHIGURE.SiteCech.delta_zero,
  SHIGURE.SiteCech.delta_one,
  SHIGURE.SiteCech.delta_two,
  SHIGURE.SiteCech.Nerve,
  SHIGURE.SiteCech.nerve,
  SHIGURE.SiteCech.Test.two,
  SHIGURE.SiteCech.Test.pairs,
  SHIGURE.SiteCech.Test.pick,
  SHIGURE.SiteCech.Test.independent,
  SHIGURE.SiteCech.Test.distinct,
  SHIGURE.SiteCech.Nerve.single,
  SHIGURE.SiteCech.Nerve.pair,
  SHIGURE.SiteCech.Nerve.combine,
  SHIGURE.SiteCech.Nerve.combine_proj,
  SHIGURE.SiteCech.Nerve.reindex,
  SHIGURE.SiteCech.Nerve.reindex_proj,
  SHIGURE.SiteCech.Nerve.reindex_id,
  SHIGURE.SiteCech.Nerve.reindex_comp,
  SHIGURE.SiteCech.restrict,
  SHIGURE.SiteCech.expand,
  SHIGURE.SiteCech.square
]

end SHIGURE.AxiomAudit.Part4SiteCover

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SiteCover
