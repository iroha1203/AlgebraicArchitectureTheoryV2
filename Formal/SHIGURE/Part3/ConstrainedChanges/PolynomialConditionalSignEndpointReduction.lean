import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignModTwoSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalLocusEndpointSquare

/-! # The fixed identification and translation after reduction

## Implementation notes

Apply the actual endpoint map. The chosen identification at
the reduced endpoint is the comparison supplied by the original
execution followed by the image of the integral identification.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open PrimitiveDiagramCoefficientContextExamples

/-- Use the translation group from the integral comparison in Corollary 8.9. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The same theory and names remain at the two ends of the loop. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Declaration for the endpoint test of Construction 8.8. Keeping the positive section on both
charts fixes the marked record whose identification is transported modulo two. -/
private abbrev decl (_ : Index) := twoSignDeclaration false
/-- The characteristic-two test of the integral record. -/
private abbrev special : Over (Spec (.of ℤ)) := Over.mk reduction
/-- Base map for Theorem 8.6, step 5. Reduction modulo two over the integer spectrum tests transport
of the fixed endpoint identification along a nonflat map. -/
private def modTwo : special ⟶ integral := Over.homMk reduction (Category.comp_id _)

local notation "G" => independentLawfulGroupoid index integral
local notation "H" => independentLawfulGroupoid index special

variable (side : EndpointChoice)
local notation "F" => (gatedIndependentIndexedEdge index integral (markedAtlasLocus index decl)
  signEdge ⋙ EndpointChoice.functor side _)
local notation "a" => Functor.obj F signAdmitted
local notation "B" => Functor.core (nativePolynomialPullback modTwo.left)
local notation "b" => Functor.obj B a
local notation "L" => coefficientLocus index modTwo decl
local notation "ep" => locusEndpointSquare index modTwo decl signEdge side
local notation "D" => endpointFiberMap L B ep a b (Iso.refl b)
local notation "x" => endpointFiberObj F a signAdmitted (Iso.refl _)

/-- Corollary 8.9. At both endpoints the swap of the integral
record stays nonidentity after reducing all coefficients modulo two. -/
theorem signEndpoint_reduction :
    letI := G
    letI := H
    ¬ Flat modTwo.left ∧ ∃ m : x ⟶ x, m.fst = signLoop ∧ (D).map m ≠ 𝟙 _ := by
  letI := G
  letI := H
  obtain ⟨m, hm, _⟩ := signEndpointLoop side
  refine ⟨twoSign_modTwo_admits.1, m, hm, ?_⟩
  intro h
  have hc : (L).map m.fst = 𝟙 _ :=
    congrArg (fun t : (D).obj x ⟶ (D).obj x => t.fst) h
  rw [hm] at hc
  have hi := congrArg (fun t : (L).obj signAdmitted ⟶ (L).obj signAdmitted =>
    (show Equiv.Perm Bool from t.hom.val.index) false) hc
  change true = false at hi
  cases hi

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
