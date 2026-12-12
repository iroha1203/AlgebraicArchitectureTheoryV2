import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficientState

/-! # The original comparison data under shared polynomial scheme pullback -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges
open NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X Y : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Transport every independent original comparison with both distinguished shared identities. -/
def coefficientComparison (U : NamedContext D K) (f : Y ⟶ X)
    {data : SharedModels X K} {A B : ChangeGroupoid (FixedTotal D U data)}
    (c : FixedTotalComparison (totalReduct D U X) data A.of B.of) :=
  (fixedComparisonEquiv D U
    ((coefficientChanges D U f data).obj A) ((coefficientChanges D U f data).obj B)).symm
    ((coefficientChanges D U f data).map ((fixedComparisonEquiv D U A B) c))

/-- Whole comparison recovery commutes with the original coefficient action. -/
theorem coefficientComparison_evaluate (U : NamedContext D K) (f : Y ⟶ X)
    {data : SharedModels X K} {A B : ChangeGroupoid (FixedTotal D U data)}
    (c : FixedTotalComparison (totalReduct D U X) data A.of B.of) :
    (fixedComparisonEquiv D U ((coefficientChanges D U f data).obj A)
      ((coefficientChanges D U f data).obj B)) (coefficientComparison D U f c) =
    (coefficientChanges D U f data).map ((fixedComparisonEquiv D U A B) c) :=
  (fixedComparisonEquiv D U ((coefficientChanges D U f data).obj A)
    ((coefficientChanges D U f data).obj B)).apply_symm_apply _

/-- Both original theory and state endpoints are the ambient images, for every fixed comparison. -/
theorem coefficientChanges_map_endpoints (U : NamedContext D K) (f : Y ⟶ X)
    {data : SharedModels X K} {A B : ChangeGroupoid (FixedTotal D U data)} (c : A ⟶ B) :
    (((coefficientChanges D U f data).map c).iso.hom.left.val =
      (totalCoefficientChange D U.ctx f).map c.iso.hom.left.val) ∧
    (((coefficientChanges D U f data).map c).iso.hom.right.val =
      (totalCoefficientChange D U.ctx f).map c.iso.hom.right.val) :=
  ⟨coefficientTotal_map_val D U f c.iso.hom.left, coefficientTotal_map_val D U f c.iso.hom.right⟩

end SHIGURE.PolynomialRealizations.FixedShared
