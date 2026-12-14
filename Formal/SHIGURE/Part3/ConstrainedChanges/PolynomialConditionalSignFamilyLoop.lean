import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDeclaredInitialArrow
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSignChangeFamily

/-! # The translation loop on the declared coefficient family

## Implementation notes

The integral record is pulled along the actual initial arrow.
The projection to the original translation still detects the swap
over every algebra, including characteristic two.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals

/-- Use the translation group from the integral comparison in Corollary 8.9. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- The same theory and names remain at the two ends of the loop. -/
private abbrev index := constantOriginalDiagramIndex twoSignSpec Index
/-- Declaration for Construction 8.8. The integral section one supplies a common record whose
translation loop can be tracked over each test algebra. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

local notation "G" => independentLawfulGroupoid index integral

local notation "p" => 𝟙 (Spec (CommRingCat.of ℤ))
local notation "A" => declaredAlgebraTests p decl
local notation "records" => testLocus index A
local notation "f₀" => declaredInitialArrow p decl
local notation "L" => coefficientBaseLocus index f₀

/-- The comparison in Corollary 8.9 remains nonidentity after
the change to any algebra, including the nonflat reduction. -/
theorem signFamilyLoop_ne (X : CommAlgCat.{0} ℤ) :
    letI := G
    ((records).map (coefficientStructureMap X).toLoc).toFunctor.map ((L).map signLoop) ≠ 𝟙 _ := by
  letI := G
  intro h
  let T := ((records).map (coefficientStructureMap X).toLoc).toFunctor
  let c := (L).obj signAdmitted
  have hi := congrArg (fun t : T.obj c ⟶ T.obj c =>
    (show Equiv.Perm Bool from t.hom.val.index) false) h
  change true = false at hi
  cases hi

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
