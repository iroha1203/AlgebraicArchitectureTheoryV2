import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalEndpointSupportedComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialProperContextModFourSign

/-! # Actual quotient support in the original rich proper context -/

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory SemanticChanges
open PolynomialIndexedOriginalDiagrams PolynomialIndexedProperContextExample PolynomialIndexedCoefficients

/-- The original rich singleton family has actual supported witnesses for
every quotient comparison into its selected source. -/
theorem properOriginalContext_quotientSupport :
    IndexedEndpointQuotientSupport
      (I := Discrete PUnit.{1}) (fun _ => finiteSpec) finiteSpec.shape (fun _ => rfl)
      (constantOriginalDiagramIndex finiteSpec (Discrete PUnit.{1}))
      (fun _ => properU) properOriginalContextInput (Discrete.mk PUnit.unit) false :=
  indexedEndpointQuotientSupport_of_injective (fun _ => finiteSpec) finiteSpec.shape (fun _ => rfl)
    (constantOriginalDiagramIndex finiteSpec (Discrete PUnit.{1}))
    (fun _ => properU) properOriginalContextInput (Discrete.mk PUnit.unit) false
    (fun _ _ _ _ => Subsingleton.elim _ _)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
