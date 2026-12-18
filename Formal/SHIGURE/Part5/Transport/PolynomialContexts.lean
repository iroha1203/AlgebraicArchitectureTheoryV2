import Formal.SHIGURE.Part5.Transport.PolynomialComparison

/-!
# 定理14.2　文脈の制限との整合

## Implementation notes

第7章の翻訳支持を含む二つの文脈対を取り、制限射を挟む両合成を照合する。
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace SHIGURE.Transport
open PolynomialRealizations (LocallyFreePolynomialModels)
open PolynomialRealizations.LocallyFreePolynomialModels

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

section Context

open SemanticChanges DeclarationContext PolynomialRealizations.SheafContextFamilies

variable {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {I : Interpretation P.theory Q.theory} {U Ub : DeclarationContext P}
  {V Vb : DeclarationContext Q}

/-- 設定14.1の翻訳支持を含む二つの文脈対での定理14.2。
宣言制限と係数変更を含む三つの関手の合成を自然同型を与える等式で比較する。 -/
theorem polynomial_context_square (small : SetTheory.RepresentativeSupported I U V)
    (large : SetTheory.RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb)
    : (interpretationPullbackFunctor (X := X) large.restrictedInterpretation ⋙
          contextRestrictionFunctor hU) ⋙ pullbackFunctor f =
        pullbackFunctor f ⋙ contextRestrictionFunctor hV ⋙
          interpretationPullbackFunctor small.restrictedInterpretation := by
  rw [supported_context_square small large hU hV, CategoryTheory.Functor.assoc,
    interpretation_coefficient_square, ← CategoryTheory.Functor.assoc,
    contextRestriction_scheme_square, CategoryTheory.Functor.assoc]

end Context
end SHIGURE.Transport
