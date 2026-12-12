import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedFiberRead

/-! # The chosen coefficient refinement on the normal form

## Implementation notes

The coherent action quotes on the specified target charts.
Thus its normal form agrees with the recorded pullback on
the nose, even for a nonflat change of coefficients.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S}
    (J : OriginalDiagramIndex P S same)
    {T U : Over (Spec (.of k))} (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "d" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J d
local notation "arrow" => coefficientBaseArrow f decl

/-- Theorem 8.6. The coefficient functor on the generated
syntax applies the actual chosen chart action between normal
form and quotation. This covers all comparison words. -/
theorem framedSyntaxFamily_map :
    letI := M
    letI := N
    ((framedSyntaxFamily J).map (arrow).toLoc).toFunctor =
      ((framedNormalForm J decl) ⋙ coefficientRecorded J f decl) ⋙ framedRestoration J d := by
  letI := M
  letI := N
  rw [framedSyntax_action, framedCoefficientAction_eq, coefficientMatrixFamily_map,
    framedFiber_normal J decl, framedFiber_restore J d]

/-- Theorem 8.6. The normal form on every object after the
coefficient change is the whole prescribed chart pullback. -/
theorem framedSyntaxFamily_obj (x : FramedSyntax J decl) :
    letI := M
    letI := N
    (framedNormalForm J d).obj (((framedSyntaxFamily J).map (arrow).toLoc).toFunctor.obj x) =
      (coefficientRecorded J f decl).obj ((framedNormalForm J decl).obj x) := by
  letI := M
  letI := N
  rw [framedSyntaxFamily_map]
  exact framedRestoration_obj J d _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
