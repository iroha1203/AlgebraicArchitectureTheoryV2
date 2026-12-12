import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalRead

/-! # Original readings commute with coefficient change

## Implementation notes

The first projection is the given translation. The second is
the inverse identification of the original bounded execution.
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

/-- For Theorem 8.6, the target of the faithful reading acts
on the whole execution by ordinary postcomposition. -/
def originalReadMap (I : Type u) [Groupoid.{u} I] (S : FiniteDiagramPresentation.{u}) :=
  (𝟭 I).prod (diagramMeaningTransport S.Execution (nativePolynomialPullback f.left))

/-- The bounded identification supplies the natural comparison
of Theorem 8.6 after reading the two original projections. -/
def originalReadSquare :
    letI := GT
    letI := GU
    pull f ⋙ originalRead J ≅ originalRead J ⋙ originalReadMap f I S := by
  letI := GT
  letI := GU
  refine NatIso.ofComponents (fun D =>
    Iso.prod (Iso.refl D.1) (Core.isoMk (originalExecutionChange J f D).symm)) ?_
  intro D E m
  apply Prod.ext
  · exact (Category.comp_id m.val.index).trans (Category.id_comp m.val.index).symm
  · apply Core.hom_ext
    change ((pull f).map m).val.whole.hom ≫ (originalExecutionChange J f E).inv =
      (originalExecutionChange J f D).inv ≫ Functor.whiskerRight m.val.whole.hom (nativePolynomialPullback f.left)
    rw [originalChange_whole]
    simp [transportWhole]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
