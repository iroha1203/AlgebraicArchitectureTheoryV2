import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSupportedVertexEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignLoop

/-! # The integral sign record with an external identity

## Implementation notes

Use the given two-chart record itself at the chosen vertex.
A nonidentity translation acts on the record, while both
representatives of the fixed identification can be identities.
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
/-- Declaration for the marked example of Construction 8.8. The positive section selects the
integral record to which the external identity identification is attached. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
local notation "G" => independentLawfulGroupoid index integral
/-- Use both charts and the original equations of the integral model. -/
private abbrev signVertexRecord : IndependentLawfulObjects (P := fun _ : Index => twoSignSpec)
    integral star := ⟨twoSignDiagram, twoSignRelations⟩
local notation "Z" => signVertexRecord
local notation "F" => originalEndpointAt index decl ()
local notation "a" => vertexRealization (same := fun _ : Index => rfl) Z ()
local notation "marked" => SupportedVertexEndpoint index decl Z ()

/-- The integral object in the supported context domain of
Corollary 8.9, using the original identity identification. -/
def signMarkedEndpoint : marked := by
  letI := G
  refine ⟨endpointFiberObj F a signAdmitted (Iso.refl _), 𝟙 star, ?_⟩
  exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg (fun t => _ ≫ t) (index.theory.map_id star ()).symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
