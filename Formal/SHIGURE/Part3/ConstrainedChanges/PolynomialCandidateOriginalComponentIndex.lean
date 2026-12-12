import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalCoefficientComponents

/-! # Translation components of the two comparisons

## Implementation notes

The equality uses the chosen translation itself. Equality
of the actions on the named columns would not suffice.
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

/-- The identity change in Theorem 8.6 keeps the original
translation of Definition 8.5 equal to the identity. -/
theorem originalUnitComponent_index :
    letI := independentLawfulGroupoid J T
    (originalUnitComponent J D).hom.val.index = 𝟙 D.1 :=
  (originalUnitArrow J D).property.1

/-- The two routes in Theorem 8.6 are compared over the identity
in the actual translation groupoid of Definition 8.5. -/
theorem originalPairComponent_index :
    letI := independentLawfulGroupoid J T
    letI := independentLawfulGroupoid J U
    letI := independentLawfulGroupoid J V
    (originalPairComponent J f g D).hom.val.index = 𝟙 D.1 :=
  (originalPairArrow J f g D).property.1

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
