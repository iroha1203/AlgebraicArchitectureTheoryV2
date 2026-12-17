import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ListingArrows
import Formal.SHIGURE.Part4.Ariadne.ListingBasis
import Formal.SHIGURE.Part4.Ariadne.ListingData
import Formal.SHIGURE.Part4.Ariadne.ListingExample
import Formal.SHIGURE.Part4.Ariadne.ListingLabels
import Formal.SHIGURE.Part4.Ariadne.ListingLoop
import Formal.SHIGURE.Part4.Ariadne.ListingObjects

/-! # Kernel audit for finite enumeration for local systems in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Listing

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Listing.labels_eq,
  SHIGURE.Ariadne.Listing.mem_original_iff,
  SHIGURE.Ariadne.Listing.mem_labels_iff,
  SHIGURE.Ariadne.Listing.vectors,
  SHIGURE.Ariadne.Listing.ofBasis,
  SHIGURE.Ariadne.Listing.swap,
  SHIGURE.Ariadne.Listing.direct,
  SHIGURE.Ariadne.Listing.reduced,
  SHIGURE.Ariadne.Listing.inconsistent,
  SHIGURE.Ariadne.Listing.no_pairs,
  SHIGURE.Ariadne.Listing.diagonal_pairs,
  SHIGURE.Ariadne.Listing.all_labels,
  SHIGURE.Ariadne.Listing.original,
  SHIGURE.Ariadne.Listing.labels,
  SHIGURE.Ariadne.ReferenceExample.loop_list,
  SHIGURE.Ariadne.Listing.mem_direct,
  SHIGURE.Ariadne.Listing.mem_reduced,
  SHIGURE.Ariadne.Listing.map_direct,
  SHIGURE.Ariadne.Listing.map_reduced
]

end SHIGURE.AxiomAudit.Part4Listing

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Listing
