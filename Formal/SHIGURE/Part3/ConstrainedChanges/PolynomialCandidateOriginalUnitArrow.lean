import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateReadingUnit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedPullbackFunctor

/-! # The original unit on marked diagrams

## Implementation notes

Use the identity comparison on the index, including when
nonidentity translations are invisible on named columns.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (D : Σ i, IndependentLawfulObjects (P := P) T i)
local notation "read" => readIndependentLawfulObjects (P := P) T
local notation "A" => Subtype.val (Sigma.snd D)
local notation "law" => Subtype.property (Sigma.snd D)
local notation "align" => same (Sigma.fst D)

/-- Theorem 8.6 compares the original pullback along the identity
to the same object of Definition 8.5, with specified whole component. -/
def originalUnitArrow :=
  readingUnit J read (pullbackIndependentData (𝟙 T) read) D
    (independentPulledExecutionIso align (𝟙 T) A law)
    (independentPulledExecutionIso_component_eqToIso align (𝟙 T) A law)
    (independentNamedPins_pullback J (𝟙 T) read D)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
