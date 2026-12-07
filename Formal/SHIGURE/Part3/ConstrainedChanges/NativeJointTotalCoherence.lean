import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # Native joint comparisons on entire model categories

The existing native square is sent through the same checked total lift and
CoGrothendieck composition comparisons. This module introduces no replacement
model category or coefficient action.
-/

universe c hc d hd
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section TotalSquareLift

variable {I : Type d} [Category.{hd} I]

/-- Lift a square at four abstract native model rows before specializing the mode or its selected contexts. -/
def totalSquare {A B C D : TheorySemantics.{d,hd,c,hc} I}
    (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D)
    (square : α ≫ β ≅ γ ≫ δ) :
    CoGrothendieck.map α ⋙ CoGrothendieck.map β ≅
      CoGrothendieck.map γ ⋙ CoGrothendieck.map δ :=
  (CoGrothendieck.mapCompIso α β).symm ≪≫
    (totalHomMap A D).mapIso square ≪≫ CoGrothendieck.mapCompIso γ δ

end TotalSquareLift

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
