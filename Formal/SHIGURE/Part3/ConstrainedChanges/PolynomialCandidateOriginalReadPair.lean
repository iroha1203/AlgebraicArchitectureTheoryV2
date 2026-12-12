import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedComparisonCells
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedCorePairCancel
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPairInverse

/-! # Compositor of the faithful original reading

## Implementation notes

Identify the original coefficient cell before cancelling the
bounded-model identifications. The index remains the identity.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

open Opposite NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (g : V ⟶ U)

local notation "GT" => independentLawfulGroupoid J T
local notation "GU" => independentLawfulGroupoid J U
local notation "GV" => independentLawfulGroupoid J V
local notation "pull" => originalIndependentPullback J
local notation "target" => restrictedComparisonFamily k I S
local notation "ambient" => comparisonFamily I S
local notation "total" => totalCoefficientFamily LocallyFreePolynomialModels.schemeCoefficientFamily
local notation "row" => originalExecution (same := same)
variable (D : Σ i, IndependentLawfulObjects (P := P) T i)

/-- For Theorem 8.6 the original marked compositor compares the
one-step and two-step identifications with precisely the same
coefficient comparison in the full diagram groupoid. -/
theorem originalRead_pair_inv :
    letI := GT
    letI := GU
    letI := GV
    (originalReadSquare J (g ≫ f)).hom.app D ≫
        (show (D.1, Core.mk (row D ⋙ nativePolynomialPullback (g.left ≫ f.left))) ⟶
          (D.1, Core.mk ((row D ⋙ nativePolynomialPullback f.left) ⋙ nativePolynomialPullback g.left)) from
          (𝟙 D.1, CoreHom.mk (Functor.isoWhiskerLeft (row D) (nativePullbackPair f.left g.left).symm))) =
      (originalRead J).map (Groupoid.inv (originalPairComponent J f g D).hom) ≫
        (originalReadSquare J g).hom.app ((pull f).obj D) ≫
        (originalReadMap g I S).map ((originalReadSquare J f).hom.app D) := by
  letI := GT
  letI := GU
  letI := GV
  have result := indexedCorePair_cancel (nativePolynomialPullback f.left) (nativePolynomialPullback g.left)
      (nativePolynomialPullback (g.left ≫ f.left)) (nativePullbackPair f.left g.left)
      (row D) (row ((pull f).obj D)) (row ((pull g).obj ((pull f).obj D)))
      (row ((pull (g ≫ f)).obj D)) (originalExecutionChange J f D)
      (originalExecutionChange J g ((pull f).obj D)) (originalExecutionChange J (g ≫ f) D)
      D.1 (originalPairComponent J f g D).hom.val.index (originalPairComponent_index J f g D)
      (originalPairComponent J f g D).hom.val.whole (originalPairComponent_whole J f g D)
  exact result

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
