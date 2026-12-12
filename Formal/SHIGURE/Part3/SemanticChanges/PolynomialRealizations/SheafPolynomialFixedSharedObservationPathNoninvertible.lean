import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveLowDegrees
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservationNoninvertible

/-! # A primitive one-edge path whose actual edge has no inverse

## Implementation notes

The degree-one equivalence recovers a change up to an invertible square.
Use that square to transport noninvertibility. Equality of the original
edge with the recovered edge would require strictly identical endpoints.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open CategoryTheory SemanticChanges
open NativeCopyingTotalConsumers.ObservationFixture (chosen)

/-- Theorem 7.7. The counit of a change presentation preserves
noninvertibility of the edge, even with independent endpoint comparisons. -/
private theorem counit_not_isIso {C A : Type*} [Category* C] [Category* A]
    (E : A ≌ ChangeGroupoid C) {X Y : C} (f : X ⟶ Y) (h : ¬ IsIso f) :
    ¬ IsIso (E.functor.obj (E.inverse.obj (change C f))).of.hom := by
  let e := (E.counitIso.app (change C f)).hom.iso
  exact fun inv => h ((Arrow.isIso_hom_iff_isIso_hom_of_isIso e.hom).mp inv)

/-- Theorem 7.7. Recover a primitive path for the observation collapse
and read its actual change. Its edge remains noninvertible. -/
theorem acceptedPath_not_isIso :
    let E := primitivePathOne chosen larger data
    ¬ IsIso (E.functor.obj (E.inverse.obj (change _ accepted))).of.hom :=
  counit_not_isIso (primitivePathOne chosen larger data) accepted accepted_not_isIso

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
