import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientInverses

/-! # Reading every pulled comparison in the original family

## Implementation notes

Test the square before choosing an inverse to the equivalence.
It compares actual functors, so the same translation and whole
marked isomorphism occur on both sides.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent IndependentMarkedDiagram

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (f : U ⟶ T) (decl : ∀ i, OriginalExtraCoordinates (P i) T)

local notation "G" => independentLawfulGroupoid J T
local notation "H" => independentLawfulGroupoid J U
local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))


local notation "M" => independentMarkedGroupoid J (readWithInverses decl)
local notation "N" => independentMarkedGroupoid J (readWithInverses pulled)

/-- Theorem 8.6. Forgetting the recovered records commutes
with the original pullback on every object and arrow. -/
theorem coefficientInverses_read :
    letI := G
    letI := H
    letI := M
    letI := N
    coefficientInverses J f decl ⋙ readMarkedFunctor J (readWithInverses pulled) =
      readMarkedFunctor J (readWithInverses decl) ⋙ originalIndependentPullback J f := by
  letI := G
  letI := H
  letI := M
  letI := N
  rfl

/-- Theorem 8.6. Every translation, including one acting
trivially on all coefficients, keeps its original index. -/
theorem coefficientInverses_index :
    letI := M
    letI := N
    ∀ {X Y : Σ i, WithInverses decl i} (m : X ⟶ Y),
      ((coefficientInverses J f decl).map m).val.index = m.val.index := by
  letI := M
  letI := N
  intro X Y m
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
