import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTestSolutionRead
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDetectSolutionLoop

/-! # Transporting a loop to every test algebra

## Implementation notes

Read the fixed realization from an actual record at the
coefficient algebra. The naturality square supplies the required
identification with its extension on each test.
-/

universe u s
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
    (side : EndpointChoice)

local notation "models" => modelComparisonFamily (testModels A)
local notation "records" => testLocus J A
local notation "read" => testChange J A edge

attribute [local instance] testLocus_isGroupoid

local notation "endpt" => FamilyComparison.comp read (EndpointChoice.family (testModels A) side)
local notation "base" => CommAlgCat.of R R

/-- Corollary 8.9. A loop at the coefficient ring that remains
nontrivial on the original record is detected on the generated
solutions at the new algebra. No faithfulness at the end is needed. -/
theorem testSolution_detect (c : (records).obj ⟨base⟩) (m : c ⟶ c)
    (fix : ((endpt).app base).map m = 𝟙 _)
    (X : CommAlgCat.{u} R)
    (ne : ((records).map (coefficientStructureMap X).toLoc).toFunctor.map m ≠ 𝟙 _)
    (E : CommAlgCat.{u} R ⥤ Type s)
    (ev : FamilyComparison (locusEndpointFamily J A edge side (((endpt).app base).obj c))
      (discreteValueFamily E)) :
    let a := ((endpt).app base).obj c
    let T := fun V => (testSolutionFamily J A edge side a E V ev).obj ⟨X⟩
    (∃ (x : T ⊤) (t : x ⟶ x), t ≠ 𝟙 x) ∧ ¬ Nonempty (T ⊥) := by
  intro a T
  let f := coefficientStructureMap X
  let L := ((records).map f.toLoc).toFunctor
  let B := ((models).map f.toLoc).toFunctor
  let q := (endpt).naturality f
  have h := endpointLoop_map L B ((endpt).app base) ((endpt).app X) q m fix
  exact detectSolutionLoop ((endpt).app X) (B.obj a) (L.obj c) (q.app c)
    (L.map m) ne h (ev.app X)
    (testSolutionEquivalence J A edge side a E ⊤ ev X)
    (testSolutionEquivalence J A edge side a E ⊥ ev X)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
