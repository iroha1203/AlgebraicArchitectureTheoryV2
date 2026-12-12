import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalUnitArrow
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPairArrow

/-! # Original marked coefficient comparisons as isomorphisms

## Implementation notes

The target is always the entire groupoid of independent diagrams.
Keep the actual arrow and its two projections for naturality.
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
    (f : U ⟶ T) (g : V ⟶ U)
    (D : Σ i, IndependentLawfulObjects (P := P) T i)

/-- The unit of Theorem 8.6 at the given original diagram of
Definition 8.5, inside the same full marked groupoid. -/
def originalUnitComponent :
    letI := independentLawfulGroupoid J T
    (originalIndependentPullback J (𝟙 T)).obj D ≅ D := by
  letI := independentLawfulGroupoid J T
  exact asIso (originalUnitArrow J D).val

/-- The compositor of Theorem 8.6 at the given original diagram
of Definition 8.5 for two arbitrary changes of coefficients. -/
def originalPairComponent :
    letI := independentLawfulGroupoid J T
    letI := independentLawfulGroupoid J U
    letI := independentLawfulGroupoid J V
    (originalIndependentPullback J g).obj ((originalIndependentPullback J f).obj D) ≅
      (originalIndependentPullback J (g ≫ f)).obj D := by
  letI := independentLawfulGroupoid J V
  exact asIso (originalPairArrow J f g D).val

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
