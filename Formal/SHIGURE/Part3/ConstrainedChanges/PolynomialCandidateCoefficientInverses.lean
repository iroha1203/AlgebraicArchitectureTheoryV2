import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateWithInverses
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateInverseFamilyPullback
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientLocus

/-! # The action on all diagrams carrying recovered inverses

## Implementation notes

Use the composite affine tests for the new records, and pull
the original marked comparison on every arrow. No invariance
assumption on unrelated objects over the new base is required.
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

local notation "pulled" => (fun i => OriginalExtraCoordinates.pullback f (decl i))


local notation "M" => independentMarkedGroupoid J (readWithInverses decl)
local notation "N" => independentMarkedGroupoid J (readWithInverses pulled)
local notation "B" => independentMarkedGroupoid J (pullbackIndependentData f (readWithInverses decl))

/-- Theorem 8.6. Keep the original chosen values after changing
base and use the complete record on every new test. -/
def pullWithInverses (i : I) (Y : WithInverses decl i) : WithInverses pulled i := by
  refine ⟨pullbackIndependentData f (readWithInverses decl) i Y,
    Y.1.val.pullInverseFamily f (decl i) Y.2.val, ?_⟩
  obtain ⟨C, tests, valid⟩ := Y.1.val.admitsMarkedAtlas_pullback f (decl i)
    (readWithInverses_admits decl i Y)
  exact ⟨C, tests, fun r => (valid r).1⟩

/-- Realize the pulled objects in the full target of Definition 8.5. -/
private def relabelInverses :
    @CategoryTheory.Functor (Σ i, WithInverses decl i) (B).toCategory
      (Σ i, WithInverses pulled i) (N).toCategory :=
  @CategoryTheory.Functor.mk (Σ i, WithInverses decl i) (B).toCategory
    (Σ i, WithInverses pulled i) (N).toCategory
    (fun X => ⟨X.1, pullWithInverses f decl X.1 X.2⟩)
    (fun {_ _} m => ⟨⟨m.val.index, m.val.whole, m.val.vertex_base⟩, m.property⟩)
    (fun _ => rfl) (fun {_ _ _} _ _ => rfl)

/-- Theorem 8.6. Coefficient change on the full family of
independent diagrams with all inverse records and comparisons. -/
def coefficientInverses :
    letI := M
    letI := N
    (Σ i, WithInverses decl i) ⥤ (Σ i, WithInverses pulled i) :=
  @CategoryTheory.Functor.comp _ (M).toCategory _ (B).toCategory _ (N).toCategory
    (pullbackIndependentMarkedFunctor J f (readWithInverses decl)) (relabelInverses J f decl)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
