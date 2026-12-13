import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexWord

/-! # Matrix expressions with independently supplied inverses

## Implementation notes

Both tables of scalar words are interpreted before either
matrix product is checked. The rank may be zero.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (P : PolynomialDiagramSpec k)

/-- Definition 8.5. A matrix of typed scalar expressions. -/
abbrev MatrixWords (R : Type u) [CommRing R] [Algebra k R] (n : ℕ) :=
  Matrix (Fin n) (Fin n) (RuleCandidate (wholeDiagramRules P R) (some (.inr PUnit.unit)))

variable {n : ℕ}

/-- Definition 8.5. Evaluate the expression in each position. -/
def matrixValue (w : MatrixWords P R n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (w i j).eval

/-- Definition 8.5. Read all entries including off-diagonal ones. -/
def matrixQuote (M : Matrix (Fin n) (Fin n) R) : MatrixWords P R n :=
  Matrix.of fun i j => scalarWord P (M i j)

/-- Matrix lemma for Theorem 8.6, step 1. Entrywise scalar evaluation recovers a quoted square
matrix before the inverse equations are imposed. -/
theorem matrixQuote_value (M : Matrix (Fin n) (Fin n) R) :
    matrixValue P (matrixQuote P M) = M := by
  ext i j
  exact scalarWord_eval P (M i j)

/-- Definition 8.5. The two independent products in the
domain of an invertible matrix expression. -/
abbrev InverseWords (R : Type u) [CommRing R] [Algebra k R] (n : ℕ) :=
  {w : MatrixWords P R n × MatrixWords P R n //
    matrixValue P w.1 * matrixValue P w.2 = 1 ∧ matrixValue P w.2 * matrixValue P w.1 = 1}

/-- Theorem 8.6. These two equations suffice to read the full GL. -/
def inverseWordsGL (w : InverseWords P R n) : Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨matrixValue P w.val.1, matrixValue P w.val.2, w.property.1, w.property.2⟩

/-- Theorem 8.6. Generate both the matrix and the inverse. -/
def inverseWordsQuote (G : Matrix.GeneralLinearGroup (Fin n) R) : InverseWords P R n :=
  ⟨⟨matrixQuote P G.val, matrixQuote P G.inv⟩, by
    simp only [matrixQuote_value, G.val_inv, G.inv_val, and_self]⟩

/-- Theorem 8.6. The two generated arrays give back the actual
comparison, including its inverse. -/
theorem inverseWordsQuote_GL (G : Matrix.GeneralLinearGroup (Fin n) R) :
    inverseWordsGL P (inverseWordsQuote P G) = G :=
  Units.ext (matrixQuote_value P G.val)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
