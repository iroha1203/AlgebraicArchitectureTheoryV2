import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextRowSquare
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedRootedContext

/-! # The supported comparison at the endpoints of the total reducts -/

universe u j h

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SemanticChanges NativeFixedReduct NativeSetFixedTheory

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X : Scheme.{u}} (data : SharedModels X K)
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]
variable {U V : NamedContext D K} (inside : U ≤ V)

/-- Reassociate the coefficient and refix functors of Construction 7.4 before
identifying their composite with the rooted coefficient action. -/
private abbrev regroup {A B C D E H : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* E] [Category* H]
    {P : A ⥤ B} {Q : E ⥤ H} {F : A ⥤ C} {G : B ⥤ D} {L : C ⥤ E} {R : D ⥤ H}
    (χ : (P ⋙ G) ⋙ R ≅ F ⋙ L ⋙ Q) : P ⋙ (G ⋙ R) ≅ (F ⋙ L) ⋙ Q :=
  χ

local notation "ctx[" S "]" =>
  transport (totalReduct D V (Comma.left S)) (totalReduct D U (Comma.left S))
    (namedTotalRestriction D inside (Comma.left S)) (𝟭 _)
    (namedRestrictionReduct D inside (Comma.left S)) (rootedData data S)

/-- API for Theorem 7.6. Give the original comparison of Construction 7.5
the same source and target functors as the fixed coefficient action of
Construction 7.4, for the polynomial mode of Setting 7.1. -/
abbrev rootedContextComparison {S T : Over X} (f : T ⟶ S) :
    ctx[S] ⋙ rootedCoefficientTotal data D U f ≅ rootedCoefficientTotal data D V f ⋙ ctx[T] :=
  regroup (rootedCoefficientContextIso data D inside f)

end SHIGURE.PolynomialRealizations.FixedShared
