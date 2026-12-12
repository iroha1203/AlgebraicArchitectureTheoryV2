import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextTowerRows
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextTower
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextRowSquare

/-! # The original coefficient compositor as a law of the context functor -/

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

section
variable {S T W : Scheme.{u}} (f : T ⟶ S) (g : W ⟶ T)

local notation "rowTowerApplication" =>
  contextTowerLawOfRows
    (A := chosenModels D V.ctx S) (B := chosenModels D U.ctx S)
    (C := chosenModels D V.ctx T) (D := chosenModels D U.ctx T)
    (E := chosenModels D V.ctx W) (H := chosenModels D U.ctx W)
    ((chosenContextFamily D S).map (homOfLE inside.choose).op.toLoc)
    ((chosenContextFamily D T).map (homOfLE inside.choose).op.toLoc)
    ((chosenContextFamily D W).map (homOfLE inside.choose).op.toLoc)
    ((chosenCoefficientFamily D V.ctx).map f.op.toLoc)
    ((chosenCoefficientFamily D V.ctx).map g.op.toLoc)
    ((chosenCoefficientFamily D V.ctx).map (g ≫ f).op.toLoc)
    ((chosenCoefficientFamily D U.ctx).map f.op.toLoc)
    ((chosenCoefficientFamily D U.ctx).map g.op.toLoc)
    ((chosenCoefficientFamily D U.ctx).map (g ≫ f).op.toLoc)
    (contextRowSquare D inside f)
    (contextRowSquare D inside g)
    (contextRowSquare D inside (g ≫ f))
    (totalCoefficientTower D V.ctx f g) (totalCoefficientTower D U.ctx f g)
    (fun i => (pullbackComp (T := DeclarationContext.Selected.theory (V.ctx.val i)) f g).hom.app)
    (fun i => (pullbackComp (T := DeclarationContext.Selected.theory (U.ctx.val i)) f g).hom.app)
    (fun i M => Functor.congr_obj (contextRestriction_scheme_square (inside.choose i) f) M)
    (fun i M => Functor.congr_obj (contextRestriction_scheme_square (inside.choose i) g) M)
    (fun i M => Functor.congr_obj (contextRestriction_scheme_square (inside.choose i) (g ≫ f)) M)

/-- Specialize the constructor of Theorem 7.6 to the functors of Setting 7.1
before supplying the three component proofs. -/
private theorem contextTowerInputs :
    type_of% rowTowerApplication :=
  rowTowerApplication

end

/-- Theorem 7.6. For the polynomial mode of Setting 7.1, restriction along
the supported inclusion of Construction 7.5 preserves the coefficient
compositor for every composable pair of scheme morphisms. -/
theorem contextRowTower {S T W : Scheme.{u}} (f : T ⟶ S) (g : W ⟶ T) :
    ContextTowerLaw (namedTotalRestriction D inside S) (namedTotalRestriction D inside T)
      (namedTotalRestriction D inside W)
      (F := totalCoefficientChange D V.ctx f) (G := totalCoefficientChange D V.ctx g)
      (K := totalCoefficientChange D V.ctx (g ≫ f))
      (F' := totalCoefficientChange D U.ctx f) (G' := totalCoefficientChange D U.ctx g)
      (K' := totalCoefficientChange D U.ctx (g ≫ f))
      (eqToIso (namedRestrictionCoefficient D inside f))
      (eqToIso (namedRestrictionCoefficient D inside g))
      (eqToIso (namedRestrictionCoefficient D inside (g ≫ f)))
      (totalCoefficientTower D V.ctx f g) (totalCoefficientTower D U.ctx f g) :=
  contextTowerInputs D inside f g
    (originalTowerComponent D V.ctx f g) (originalTowerComponent D U.ctx f g)
    (fun i => originalTowerFiber (inside.choose i) f g)

end SHIGURE.PolynomialRealizations.FixedShared
