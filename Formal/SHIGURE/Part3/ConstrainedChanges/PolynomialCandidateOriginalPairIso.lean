import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComponentWhole

/-! # Naturality of the original coefficient compositor

## Implementation notes

Project the comparison of two coefficient routes to the original
translation and the whole natural isomorphism on the path quotient.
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

/-- Theorem 8.6 gives a natural comparison from successive
pullback to direct pullback on the full diagrams of Definition 8.5. -/
def originalPairIso :
    letI := GT
    letI := GU
    letI := GV
    pull f ⋙ pull g ≅ pull (g ≫ f) := by
  letI := GT
  letI := GU
  letI := GV
  refine NatIso.ofComponents (fun D => originalPairComponent J f g D) ?_
  intro D E m
  rw [Functor.comp_map]
  apply originalSquare J
  · rw [originalChange_index, originalChange_index, originalChange_index,
      originalPairComponent_index, originalPairComponent_index]
    exact (Category.comp_id m.val.index).trans (Category.id_comp m.val.index).symm
  · rw [originalChange_whole, originalChange_whole, originalChange_whole,
      originalPairComponent_whole, originalPairComponent_whole]
    exact pairRoute_natural (nativePolynomialPullback f.left) (nativePolynomialPullback g.left)
      (nativePolynomialPullback (g.left ≫ f.left)) (nativePullbackPair f.left g.left)
      (originalExecutionChange J f D) (originalExecutionChange J g ((pull f).obj D))
      (originalExecutionChange J (g ≫ f) D)
      (originalExecutionChange J f E) (originalExecutionChange J g ((pull f).obj E))
      (originalExecutionChange J (g ≫ f) E) m.val.whole

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
