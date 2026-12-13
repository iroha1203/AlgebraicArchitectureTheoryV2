import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignLoop
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # A nonidentity comparison in both endpoint fibers

## Implementation notes

Keep the actual integral record. The endpoint action of the swap
is trivial, so the identity identification permits it.
The marked comparison still retains its original index.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- The translation group in Definition 8.5 may act trivially on names. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Index for Construction 8.8. Constant theory data let the swap act trivially at both endpoints
while retaining its permutation in the record. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Retain the positive prescription of Definition 8.5. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

local notation "G" => independentLawfulGroupoid index integral
local notation "gate" => markedAtlasLocus index decl

variable (side : EndpointChoice)
local notation "F" => (gatedIndependentIndexedEdge index integral gate signEdge ⋙
    EndpointChoice.functor side _)
local notation "a" => Functor.obj F signAdmitted

/-- Corollary 8.9. At either end the induced comparison of
the actual fixed record remains nonidentity. -/
theorem signEndpointLoop :
    letI := G
    let x := endpointFiberObj F a signAdmitted (Iso.refl _)
    ∃ m : x ⟶ x, m.fst = signLoop ∧ m ≠ 𝟙 x := by
  letI := G
  intro x
  have h : (F).map signLoop ≫ x.iso.hom = x.iso.hom := by
    rw [signLoop_map, Category.id_comp]
  let m := endpointFiberHom F a (x := x) (y := x) signLoop h
  exact ⟨m, rfl, fun e => signLoop_ne (congrArg (fun t : x ⟶ x => t.fst) e)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
