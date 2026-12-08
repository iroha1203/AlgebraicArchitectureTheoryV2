import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContext
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservation

/-! # The fixed polynomial value remains fixed after dropping the two observations -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open CategoryTheory SemanticChanges
open NativeCopyingTotalConsumers.ObservationFixture (chosen ctx)
open NativeCopyingTotalConsumers.ObservationSortContext (selected strictlySmaller)
open SheafPolynomialBasicExamples (base)

/-- The original larger context cannot be recovered after dropping the two observations. -/
theorem forgetsOriginalObservations : ¬ ctx ≤ selected := strictlySmaller

/-- Restrict the original observation model along its proper supported inclusion. -/
private abbrev supportedRestriction : FixedTotal chosen larger data ⥤ FixedTotal chosen smaller data :=
  restrictTotal chosen (X := base) (U := smaller) (V := larger) (data := data) inside

/-- The original accepted collapse is a fixed arrow after proper supported
restriction. The whole change comparison is given by `restrictChanges_forget`. -/
def retainedCollapse :=
  supportedRestriction.map (X := object) (Y := object) accepted

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
