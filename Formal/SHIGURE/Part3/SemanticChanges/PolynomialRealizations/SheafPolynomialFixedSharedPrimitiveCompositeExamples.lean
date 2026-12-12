import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveFace
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedPrimitiveObservation

/-! # A fixed observation distinguishes the composite from the identity -/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open CategoryTheory SemanticChanges
open NativeCopyingTotalConsumers.ObservationFixture (chosen)

/-- Theorem 7.7. Composing with the identity retains the collapse on
the state sort while leaving the shared observation fixed. -/
theorem composite_accepted :
    primitiveComposite chosen larger (recover chosen larger accepted)
      (recover chosen larger (𝟙 object)) = recover chosen larger accepted :=
  (recover_comp chosen larger accepted (𝟙 object)).symm.trans
    (congrArg (recover chosen larger) (Category.comp_id accepted))

/-- Theorem 7.7. Reading only the target observation cannot justify
replacing this composite by an identity. -/
theorem composite_ne_id :
    primitiveComposite chosen larger (recover chosen larger accepted)
      (recover chosen larger (𝟙 object)) ≠ recover chosen larger (𝟙 object) := by
  rw [composite_accepted]
  exact fun h => accepted_ne_id
    ((primitiveFixedHomEquiv chosen larger object object).symm.injective h)

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
