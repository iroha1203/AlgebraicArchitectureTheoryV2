import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalLinearMatrices
import Mathlib.Data.ZMod.Basic

/-!
# Generic extraction on raw nonlinear and linear families

These examples exercise Lemma 8.4 of Chapter 8. The square family is
defined on actual algebra elements before extracting its polynomial.
Its failure of additivity over the integers distinguishes naturality
from the additional linearity premise in the matrix correspondence.

## Implementation notes

The examples use the semantic constructors directly. In particular, the
square is not introduced by evaluating an already chosen polynomial, and
the identity linear family is not introduced by a chosen matrix. Empty
coordinate types and the zero ring use the same correspondences.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples

open MvPolynomial

variable (R : Type) [CommRing R]

/-- Chapter 8.2's nonlinear natural operation, defined directly on algebra elements. -/
def square : NaturalMap R Unit Unit where
  app _ _ _ x _ := x () ^ 2
  naturality f x _ := map_pow f (x ()) 2

/-- Evaluation formula for Lemma 8.4. The square tests generic extraction without assuming
linearity. Over the integers the family fails additivity, as shown below. -/
theorem square_apply (S : Type) [CommRing S] [Algebra R S] (x : Unit → S) :
    (square R).app S x () = x () ^ 2 := rfl

/-- Lemma 8.4 extracts the square monomial by applying the raw family to the generic input. -/
theorem extract_square : extract (square R) = fun _ => (X () : MvPolynomial Unit R) ^ 2 := rfl

/-- The extracted square monomial recovers the raw square over every coefficient algebra. -/
theorem evaluate_square :
    evaluate (fun _ : Unit => (X () : MvPolynomial Unit R) ^ 2) = square R :=
  evaluate_extract (square R)

/-- Polynomial uniqueness here comes from all algebras, including the generic polynomial algebra. -/
theorem square_polynomial_unique (p : Unit → MvPolynomial Unit R)
    (h : evaluate p = square R) : p = fun _ => (X () : MvPolynomial Unit R) ^ 2 := by
  have hp := congrArg extract h
  simpa only [extract_evaluate, extract_square] using hp

/-- The raw square fails additivity on the explicit integer inputs `1` and `1`. -/
theorem square_int_not_additive :
    (square ℤ).app ℤ ((fun _ => 1) + (fun _ => 1)) () ≠
      (square ℤ).app ℤ (fun _ => 1) () + (square ℤ).app ℤ (fun _ => 1) () := by
  norm_num [square]

/-- The natural square cannot be the underlying family of any natural linear family over integers. -/
theorem square_not_naturalLinearMap :
    ¬ ∃ F : NaturalLinearMap ℤ Unit Unit, F.toNaturalMap = square ℤ := by
  rintro ⟨F, h⟩
  apply square_int_not_additive
  have ha := congrFun ((F.app ℤ).map_add (fun _ => 1) (fun _ => 1)) ()
  have he (x : Unit → ℤ) : F.app ℤ x () = (square ℤ).app ℤ x () :=
    congrArg (fun G : NaturalMap ℤ Unit Unit => G.app ℤ x ()) h
  simpa only [he, Pi.add_apply] using ha

/-- The identity gives a semantic linear family before any matrix is chosen. -/
def identity (ι : Type) : NaturalLinearMap R ι ι where
  app _ _ _ := LinearMap.id
  naturality _ _ _ := rfl

/-- The standard-basis extraction of the raw identity family is the identity matrix. -/
theorem extractMatrix_identity (ι : Type) [Fintype ι] [DecidableEq ι] :
    extractMatrix (identity R ι) = (1 : Matrix ι ι R) :=
  LinearMap.toMatrix'_id

/-- Lemma 8.4 reconstructs the raw identity family from its extracted identity matrix. -/
theorem evaluateMatrix_identity (ι : Type) [Fintype ι] [DecidableEq ι] :
    evaluateMatrix (1 : Matrix ι ι R) = identity R ι := by
  rw [← extractMatrix_identity R ι]
  exact NaturalLinearMap.ext (evaluateMatrix_extract_app (identity R ι))

/-- With zero input rank, a polynomial family is still extracted and reconstructed. -/
theorem empty_input_polynomial (p : Unit → MvPolynomial Empty R) :
    extract (evaluate p) = p :=
  extract_evaluate p

/-- With zero output rank, no output equation is needed for the polynomial correspondence. -/
theorem empty_output_polynomial (F : NaturalMap R Unit Empty) :
    evaluate (extract F) = F :=
  evaluate_extract F

/-- Zero input rank forces every evaluated linear output to zero, by the empty sum. -/
theorem empty_input_matrix_apply (M : Matrix Unit Empty R)
    (S : Type) [CommRing S] [Algebra R S] (x : Empty → S) :
    (evaluateMatrix M).app S x () = 0 := by
  simp [evaluateMatrix, Matrix.mulVec, dotProduct]

/-- The matrix correspondence permits zero output rank as well as zero input rank. -/
theorem empty_output_matrix (F : NaturalLinearMap R Unit Empty) :
    evaluateMatrix (extractMatrix F) = F :=
  NaturalLinearMap.ext (evaluateMatrix_extract_app F)

/-- The same polynomial inverse law applies to the zero coefficient ring `ZMod 1`. -/
theorem zero_ring_polynomial (F : NaturalMap (ZMod 1) Unit Unit) :
    evaluate (extract F) = F :=
  evaluate_extract F

/-- The same matrix inverse law applies to the zero coefficient ring `ZMod 1`. -/
theorem zero_ring_matrix (M : Matrix Unit Unit (ZMod 1)) :
    extractMatrix (evaluateMatrix M) = M :=
  extractMatrix_evaluateMatrix M

end SHIGURE.ConstrainedChanges.PolynomialNaturalMaps.Examples
