import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignMarkedEndpoint

/-! # A supported fixed loop

## Implementation notes

Only the external identification needs a chosen representative.
The translation of the comparison may be different.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open RealizationFamilies AlgebraicGeometry CategoryTheory PolynomialRealizations DeclarationContext
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals PolynomialCandidateNativePins

/-- The translation group acts trivially on the names of the integral model. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The common endpoint of the two loops in Definition 8.5. -/
private abbrev star : Index := SingleObj.star _
/-- Constant translation data for the integral example of Theorem 8.6. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Declaration for the loop test of Construction 8.8. The common positive prescription fixes the
marked object while the comparison varies its translation. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
local notation "G" => independentLawfulGroupoid index integral
/-- Use both charts and the original equations of the integral model. -/
private abbrev signVertexRecord : IndependentLawfulObjects (P := fun _ : Index => twoSignSpec)
    integral star := ⟨twoSignDiagram, twoSignRelations⟩
local notation "Z" => signVertexRecord
local notation "F" => originalEndpointAt index decl ()
local notation "a" => vertexRealization (same := fun _ : Index => rfl) Z ()

/-- A comparison above the original identity identification of
Corollary 8.9 with a nontrivial translation index. -/
def signMarkedLoop : signMarkedEndpoint ⟶ signMarkedEndpoint := by
  letI := G
  let x := signMarkedEndpoint.1
  have h : (F).map signLoop ≫ x.iso.hom = x.iso.hom := by
    have hh : (F).map signLoop = 𝟙 _ := signLoop_map .source
    rw [hh, Category.id_comp]
  exact InducedCategory.homMk (endpointFiberHom F a (x := x) (y := x) signLoop h)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
