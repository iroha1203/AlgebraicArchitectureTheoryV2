import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalDeclaredAlgebraTests
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignModTwoSquare

/-! # Testing the declared coefficients at the reduction modulo two

## Implementation notes

The algebra homomorphism determines the scheme arrow. This
checks it against the nonflat arrow of the two-chart computation.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution PolynomialSupportedTerminals
open PrimitiveDiagramCoefficientContextExamples

/-- Use the translation group from the integral comparison in Corollary 8.9. -/
private abbrev Index := SingleObj (Equiv.Perm Bool)
/-- Declaration for the coefficient test of Construction 8.8. The positive integral section
specifies the family used to identify the scheme map induced by reduction modulo two. -/
private abbrev decl (_ : Index) := twoSignDeclaration false

/-- Construction 8.8. The diagram of algebras sends the map
out of the original coefficient ring to the same nonflat map
used on the signed records of Theorem 8.6. -/
theorem signDeclared_reduction :
    let g := coefficientStructureMap (CommAlgCat.of ℤ (ZMod 2))
    let T := declaredAlgebraTests (𝟙 (Spec (.of ℤ))) decl
    (T.map g).val.unop.left = reduction ∧ ¬ Flat (T.map g).val.unop.left := by
  intro g T
  have h : (T.map g).val.unop.left = reduction := by
    rw [declaredAlgebraTests_map]
    rfl
  rw [h]
  exact ⟨rfl, twoSign_modTwo_admits.1⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
