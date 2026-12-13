import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRecoverEvaluatedLoop

/-! # Recovering the swap on the actual syntax solutions

## Implementation notes

Use either end of the same integral diagram. No evaluation into
a discrete target can remove this comparison while keeping the
record and its identification.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for the syntax test of Corollary 8.9. Constant theory data give a swap with identity
endpoint action whose lift can be sought among solution comparisons. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Retain the positive prescription of Definition 8.5. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

local notation "G" => independentLawfulGroupoid index integral
local notation "gate" => markedAtlasLocus index decl

variable (side : EndpointChoice)
local notation "F" => (gatedIndependentIndexedEdge index integral gate signEdge ⋙
    EndpointChoice.functor side _)
local notation "a" => Functor.obj F signAdmitted

/-- Corollary 8.9. For any allowed evaluation of this record the
translation swap lifts to (8.1) and is nonidentity on the syntax side. -/
theorem signSolutionLoop {Z : Type*} :
    letI := G
    let x := endpointFiberObj F a signAdmitted (Iso.refl _)
    ∀ (E : EndpointFiber F a ⥤ Discrete Z) (V : Set Z), (E.obj x).as ∈ V →
      ∃ (y : EvaluatedFiber E V) (f : y ⟶ y) (h : y.fst = x),
        (eqToHom h.symm ≫ f.fst ≫ eqToHom h).fst = signLoop ∧
        (framedEndpointRecovery index integral decl signEdge side a E V).inverse.map f ≠ 𝟙 _ := by
  letI := G
  intro x E V hv
  obtain ⟨m, hm, ne⟩ := signEndpointLoop side
  let e := framedEndpointRecovery index integral decl signEdge side a E V
  obtain ⟨y, f, h, hf, different⟩ := recoverEvaluatedLoop E V e x m ne hv
  exact ⟨y, f, h, (congrArg (fun t : x ⟶ x => t.fst) hf).trans hm, different⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
