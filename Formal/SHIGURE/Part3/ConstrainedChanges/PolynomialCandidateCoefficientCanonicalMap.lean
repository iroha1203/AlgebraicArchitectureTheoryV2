import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientBaseRecorded

/-! # The actual coefficient action of recorded matrices

## Implementation notes

Apply the coherent family to the arrow determined by an arbitrary
scheme map and its pulled values. The resulting functor and evaluation
square use the same refinement as the original matrix action.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

open Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)

open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))
local notation "M" => recordedMatrixGroupoid J decl
local notation "N" => recordedMatrixGroupoid J pulled
local notation "b" => coefficientBaseArrow f decl

/-- In Theorem 8.6 the coefficient pseudofunctor is the given
re-extraction functor on records, inverse entries and all matrix arrows. -/
theorem coefficientBaseRecorded_map :
    letI := M
    letI := N
    coefficientBaseRecorded J b = coefficientRecorded J f decl := by
  letI := M
  letI := N
  exact extendCoefficientAction_map (coefficientDeclarations P) (coefficientBaseRecordedCat J)
    (recordedAtPulledValues J) f.op decl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
