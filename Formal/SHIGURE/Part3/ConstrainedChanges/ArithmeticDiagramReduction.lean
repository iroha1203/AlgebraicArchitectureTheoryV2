import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramCoefficients
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramExample
import Mathlib.Data.ZMod.Basic

/-! # A nonflat change of coefficients creates a point of the scalar Law locus -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLawExample

open PolynomialRealizations SemanticChanges.CompletionCandidates GeneralQuadraticExamples

/-- Apply reduction to all coefficients and the whole original diagram. -/
def reduce : ℤ →ₐ[ℤ] ZMod 2 := Algebra.ofId _ _

/-- Over ℤ the equation twice the square equals zero fails at one. -/
theorem original_fails : ¬ (constraints 0).Holds quadraticSemantic := by
  intro h
  have e := congrFun (h () () ℤ ⟨fun _ _ => 1⟩) (0 : Fin 1)
  change (1 : ℤ) ^ 2 + 1 ^ 2 = algebraMap ℤ ℤ (algebraMap ℤ ℤ 0) * 1 ^ 2 at e
  norm_num at e

/-- The very same Law now holds on every algebra over the residue field.
The previous positive test transports by the actual semantic coefficient map. -/
theorem reduced_holds :
    (constraints 0).Holds ((semanticDiagramCoefficientFunctor reduce).obj quadraticSemantic) := by
  intro v i S _ _ x
  have e := (constraints 2).holds_map reduce quadraticSemantic model_test.1 v i S x
  funext j
  refine (congrFun e j).trans ?_
  have h : algebraMap ℤ (ZMod 2) 2 = algebraMap ℤ (ZMod 2) 0 := by
    rw [map_ofNat, map_zero]
    decide
  exact congrArg (fun c => algebraMap (ZMod 2) S c *
    ((((semanticDiagramCoefficientFunctor reduce).obj quadraticSemantic).models v).val.arithmetic
      (algebraMap ℤ (ZMod 2)) S |>.value x ArithmeticMovingExample.square) j) h

/-- The changed diagram has an actual ring point after reduction. -/
def reducedPoint : (constraints 0).compile.chart.CoordinateRing →ₐ[ℤ] ZMod 2 :=
  (constraints 0).ringPoints.symm ⟨_, reduced_holds⟩

/-- The whole diagram, including parameters and marked inverses, is retained. -/
theorem reduced_recovers :
    ((constraints 0).ringPoints reducedPoint).val =
      (semanticDiagramCoefficientFunctor reduce).obj quadraticSemantic :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

end SHIGURE.ConstrainedChanges.DiagramLawExample
