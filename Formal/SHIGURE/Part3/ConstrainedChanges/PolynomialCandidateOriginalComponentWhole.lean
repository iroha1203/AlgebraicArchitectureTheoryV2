import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalChangeWhole

/-! # Whole projections of the original marked components

## Implementation notes

Use the two projections retained when constructing the components.
The execution comparison is on the original quotient category.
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

local notation "GT" => independentLawfulGroupoid J T
local notation "GU" => independentLawfulGroupoid J U
local notation "GV" => independentLawfulGroupoid J V
local notation "pull" => originalIndependentPullback J

variable (D : Σ i, IndependentLawfulObjects (P := P) T i)

local notation "row" => originalExecution (same := same)
local notation "changeAt" => originalExecutionChange J

/-- The original unit of Theorem 8.6 on the whole execution of
Definition 8.5 is the specified native unit after identification. -/
theorem originalUnitComponent_whole :
    letI := GT
    (originalUnitComponent J D).hom.val.whole =
      unitRoute (row D) (row ((pull (𝟙 T)).obj D)) (changeAt (𝟙 T) D) :=
  (originalUnitArrow J D).property.2

/-- The whole execution of Definition 8.5 sees the actual native
coefficient compositor transported through the three identifications. -/
theorem originalPairComponent_whole :
    letI := GT
    letI := GU
    letI := GV
    (originalPairComponent J f g D).hom.val.whole =
      pairRoute (nativePolynomialPullback f.left) (nativePolynomialPullback g.left)
        (nativePolynomialPullback (g.left ≫ f.left)) (nativePullbackPair f.left g.left)
        (row D) (row ((pull f).obj D)) (row ((pull g).obj ((pull f).obj D)))
        (row ((pull (g ≫ f)).obj D))
        (changeAt f D) (changeAt g ((pull f).obj D)) (changeAt (g ≫ f) D) :=
  (originalPairArrow J f g D).property.2

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
