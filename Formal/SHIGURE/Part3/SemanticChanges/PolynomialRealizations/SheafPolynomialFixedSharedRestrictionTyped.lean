import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRestrictionReadout

/-! # The ordinary restriction with the endpoint types of the total reducts -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges SheafContextFamilies NativeSetFixedTheory

variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]


variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {U V W : NamedContext D K}

/-- API for Theorem 7.6. Express the ordinary context functor from
Construction 7.5 with the endpoints used by the two total reducts.
This keeps the comparison independent of the context diagram's packaging. -/
def namedTotalRestriction (i : U ≤ V) (T : Scheme.{u}) :
    TotalCategory (chosenModels D V.ctx T).toPseudoFunctor' ⥤
      TotalCategory (chosenModels D U.ctx T).toPseudoFunctor' :=
  polynomialChosenModeContextChange D i.choose T

/-- Theorem 7.6, input for the transport of the shared data of Setting 7.1. -/
theorem namedRestrictionReduct (i : U ≤ V) (T : Scheme.{u}) :
    totalReduct D V T ⋙ 𝟭 _ = namedTotalRestriction D i T ⋙ totalReduct D U T :=
  total_reduct_context D i T

omit [IsEmpty K.Rel] [IsEmpty K.Partial] in
/-- Theorem 7.6, the unrestricted total categories already compose by
the two supported context inclusions of Construction 7.5. -/
theorem namedRestrictionComp (i : U ≤ V) (j : V ≤ W) (T : Scheme.{u}) :
    namedTotalRestriction D j T ⋙ namedTotalRestriction D i T =
      namedTotalRestriction D (i.trans j) T :=
  totalContext_comp D i.choose j.choose T

end SHIGURE.PolynomialRealizations.FixedShared
