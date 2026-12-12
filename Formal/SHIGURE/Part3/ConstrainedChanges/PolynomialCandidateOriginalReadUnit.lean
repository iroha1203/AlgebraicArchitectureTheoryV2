import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedComparisonCells
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalUnitIso

/-! # The unit under the faithful reading

## Implementation notes

Check the actual translation and the underlying natural
transformation at each vertex of the quotient diagram.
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

/-- For Theorem 8.6 the original marked unit evaluates to the
scheme coefficient unit through the one-step identification. -/
theorem originalRead_unit :
    letI := GT
    (originalReadSquare J (𝟙 T)).hom.app D ≫
        ((target).mapId ⟨op T⟩).hom.toNatTrans.app ((originalRead J).obj D) =
      (originalRead J).map ((originalUnitIso (T := T) J).hom.app D) := by
  letI := GT
  have cell : ((target).mapId ⟨op T⟩).hom.toNatTrans.app ((originalRead J).obj D) =
      (𝟙 D.1, CoreHom.mk (Functor.isoWhiskerLeft (row D) (nativePolynomialPullbackUnit T.left))) :=
    indexedUnit total I S.Execution (T := T) D.1 (row D)
  rw [cell]
  apply Prod.ext
  · change 𝟙 D.1 ≫ 𝟙 D.1 = (originalUnitComponent J D).hom.val.index
    exact (Category.id_comp _).trans (originalUnitComponent_index J D).symm
  · apply Core.hom_ext
    exact congrArg Iso.hom (originalUnitComponent_whole J D).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
