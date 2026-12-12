import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestChange

/-! # The actual family of fixed endpoints

## Implementation notes

A single model at the coefficient ring suffices. Use the unit
and compositor of its model family to produce every identification
for extension along a test algebra map.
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

variable {R : Type u} [CommRing R] (A : CommAlgCat.{u} R ⥤ CoefficientBase P)
    (edge : S.Edge)
    (side : EndpointChoice) (a : ModelGroupoid ((testModels A).obj ⟨CommAlgCat.of R R⟩))

local notation "models" => modelComparisonFamily (testModels A)
local notation "fixed" => coefficientRealizationPoint models a
local notation "records" => testLocus J A
local notation "read" => testChange J A edge

/-- In Construction 8.8 all admitted record comparisons are
invertible, independently of the chosen end or fixed model. -/
theorem testLocus_isGroupoid (X : CommAlgCat.{u} R) :
    IsGroupoid ((records).obj ⟨X⟩) := by
  letI := independentLawfulGroupoid J (A.obj X).1.unop
  exact inferInstanceAs (IsGroupoid (markedAtlasLocus J (A.obj X).2).FullSubcategory)

/-- Construction 8.8. The first two-fiber product over the actual
selected end of the chosen change, based at one realization. -/
def locusEndpointFamily :=
  endpointChangeFamily records models ((read).comp (side.family (testModels A)))
    (fixedModelPoint fixed)

omit [Groupoid I] in
/-- The original identification in Construction 8.8 is with
the actual coefficient extension of the single model. -/
theorem locusEndpointFamily_point (X : CommAlgCat.{u} R) :
    ((fixedModelPoint fixed).app X).obj ⟨PUnit.unit⟩ =
      ((models).map (coefficientStructureMap X).toLoc).toFunctor.obj a :=
  coefficientRealizationPoint_component models a X

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
