import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextUnitRows
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextUnitComponents
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextRowSquare

/-! # The original coefficient unit as a law of the context functor -/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {K : Signature.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

/-- Theorem 7.6. The polynomial mode of Setting 7.1 supplies both actual
units and their compatibility at every retained sort of the chosen theories. -/
theorem contextRowUnit (S : Scheme.{u}) :
    ContextUnitLaw (namedTotalRestriction D inside S)
      (eqToIso (namedRestrictionCoefficient D inside (𝟙 S)))
      (totalCoefficientUnit D V.ctx S) (totalCoefficientUnit D U.ctx S) :=
  contextUnitLawOfRows (A := chosenModels D V.ctx S) (B := chosenModels D U.ctx S)
    ((chosenContextFamily D S).map (homOfLE inside.choose).op.toLoc)
    ((chosenCoefficientFamily D V.ctx).map (𝟙 S).op.toLoc)
    ((chosenCoefficientFamily D U.ctx).map (𝟙 S).op.toLoc)
    (contextRowSquare D inside (𝟙 S))
    (totalCoefficientUnit D V.ctx S) (totalCoefficientUnit D U.ctx S)
    (fun i => (pullbackId (T := DeclarationContext.Selected.theory (V.ctx.val i)) S).hom.app)
    (fun i => (pullbackId (T := DeclarationContext.Selected.theory (U.ctx.val i)) S).hom.app)
    (fun i M => Functor.congr_obj (contextRestriction_scheme_square (inside.choose i) (𝟙 S)) M)
    (originalUnitComponent D V.ctx S) (originalUnitComponent D U.ctx S)
    (fun i => originalUnitFiber (inside.choose i) S)

end SHIGURE.PolynomialRealizations.FixedShared
