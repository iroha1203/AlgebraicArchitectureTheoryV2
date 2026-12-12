import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionTyped

/-! # The original coefficient square on row maps -/

universe u j h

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

/-- Theorem 7.6. Read the supported square of Construction 7.5 on the
original row maps, before forming a unit or a tower. -/
theorem contextRowSquare {S T : Scheme.{u}} (f : T ⟶ S) :
    CoGrothendieck.map (F := (chosenModels D V.ctx S).toPseudoFunctor')
      (G := (chosenModels D U.ctx S).toPseudoFunctor')
      ((chosenContextFamily D S).map (homOfLE inside.choose).op.toLoc) ⋙
    CoGrothendieck.map (F := (chosenModels D U.ctx S).toPseudoFunctor')
      (G := (chosenModels D U.ctx T).toPseudoFunctor')
      ((chosenCoefficientFamily D U.ctx).map f.op.toLoc) =
    CoGrothendieck.map (F := (chosenModels D V.ctx S).toPseudoFunctor')
      (G := (chosenModels D V.ctx T).toPseudoFunctor')
      ((chosenCoefficientFamily D V.ctx).map f.op.toLoc) ⋙
    CoGrothendieck.map (F := (chosenModels D V.ctx T).toPseudoFunctor')
      (G := (chosenModels D U.ctx T).toPseudoFunctor')
      ((chosenContextFamily D T).map (homOfLE inside.choose).op.toLoc) :=
  totalCoefficient_context D inside f

/-- The same square of Construction 7.5 with the total reduct endpoints
of Setting 7.1, used by the unit and composition laws of Theorem 7.6. -/
theorem namedRestrictionCoefficient {S T : Scheme.{u}} (f : T ⟶ S) :
    namedTotalRestriction D inside S ⋙ totalCoefficientChange D U.ctx f =
      totalCoefficientChange D V.ctx f ⋙ namedTotalRestriction D inside T :=
  contextRowSquare D inside f

end SHIGURE.PolynomialRealizations.FixedShared
