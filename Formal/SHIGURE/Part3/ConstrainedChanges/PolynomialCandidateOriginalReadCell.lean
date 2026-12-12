import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedComparisonCells

/-! # Reading the indexed compositor on an original object

## Implementation notes

Name the two endpoint functors of the coefficient cell before
composing with the original comparison.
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

/-- The target comparison of Theorem 8.6 is the identity on
translations paired with the native change on the whole execution. -/
theorem originalRead_cell :
    letI := GT
    (show (D.1, Core.mk (row D ⋙ nativePolynomialPullback (g.left ≫ f.left))) ⟶
        (D.1, Core.mk ((row D ⋙ nativePolynomialPullback f.left) ⋙ nativePolynomialPullback g.left)) from
        ((target).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((originalRead J).obj D)) =
      (𝟙 D.1, CoreHom.mk (Functor.isoWhiskerLeft (row D) (nativePullbackPair f.left g.left).symm)) :=
    indexedPair total I S.Execution (T := T) D.1 (row D) f g

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
