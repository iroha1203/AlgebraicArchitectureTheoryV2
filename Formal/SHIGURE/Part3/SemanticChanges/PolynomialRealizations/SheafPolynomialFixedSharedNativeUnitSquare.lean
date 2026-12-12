import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedCoefficientUnit
/-! # Supported context unit modification of the actual rooted polynomial comparison -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- Theorem 7.6. Give the original unit square at the transport functor
of Setting 7.1 so the fiber lifts use the same object equality. -/
theorem nativeUnitSquare (C : NamedContext D K) (S : Over X)
    (M : (totalReduct D C S.left).Fiber (rootedData data S)) :
    (totalReduct D C S.left).map ((totalCoefficientUnit D C.ctx S.left).hom.app M.val) ≫
        eqToHom M.property =
      eqToHom ((transport (totalReduct D C S.left) (totalReduct D C S.left)
        (totalCoefficientChange D C.ctx (𝟙 S.left)) (SharedModels.pullback (𝟙 S.left))
        (totalReduct_coefficient D C (𝟙 S.left)) (rootedData data S)).obj M).property ≫
        ((SharedModels.pullbackId S.left).app (rootedData data S)).hom :=
  coefficientTotal_unit_square D C (rootedData data S) M

end SHIGURE.PolynomialRealizations.FixedShared
