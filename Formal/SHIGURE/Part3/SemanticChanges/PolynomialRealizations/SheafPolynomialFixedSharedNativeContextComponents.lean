import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedNativeContextVertical

/-! # Original vertical components of native polynomial context comparisons -/

universe u v j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SemanticChanges
open SheafContextFamilies NativeFixedReduct NativeSetFixedTheory LocallyFreePolynomialModels
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

local notation "restrict[" S "]" => polynomialChosenModeContextChange D inside.choose S
local notation "coefficient[" C "," q "]" => totalCoefficientChange D (NamedContext.ctx C) q
local notation "chi[" f "]" => totalCoefficientContextIso D inside f

/-- Reading the actual context action on a vertical arrow uses its
original restriction component. -/
theorem context_verticalArrow {C E : D.ClosedContextFamily} (sub : C ≤ E)
    (S : Scheme.{u}) (i : J) {A B : (chosenModels D E S).obj (op i)} (H : A ⟶ B) :
    type_of% (map_verticalArrow (F := chosenModels D E S) (G := chosenModels D C S)
      ((chosenContextFamily D S).map (homOfLE sub).op.toLoc) i H) :=
  map_verticalArrow (F := chosenModels D E S) (G := chosenModels D C S)
    ((chosenContextFamily D S).map (homOfLE sub).op.toLoc) i H

omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- The original total mixed comparison has the actual polynomial
interpretation/scheme comparison at its original theory index. -/
theorem totalCoefficientContext_component {S T : Scheme.{u}} (f : T ⟶ S)
    (A : TotalCategory (chosenModels D V.ctx S).toPseudoFunctor') :
    type_of% ((eqToHom_app (totalCoefficient_context D inside f) A).trans
      (verticalArrow_eqToHom (chosenModels D U.ctx T) A.base (Functor.congr_obj
        (polynomialChosenModeContextChange_scheme_square D inside.choose S f A.base) A.fiber)).symm) :=
  (eqToHom_app (totalCoefficient_context D inside f) A).trans
    (verticalArrow_eqToHom (chosenModels D U.ctx T) A.base (Functor.congr_obj
      (polynomialChosenModeContextChange_scheme_square D inside.choose S f A.base) A.fiber)).symm

end SHIGURE.PolynomialRealizations.FixedShared
