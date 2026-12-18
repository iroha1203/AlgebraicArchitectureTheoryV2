import Formal.SHIGURE.Part5.Transport.PolynomialComparison

/-!
# 定理14.2　元の構造と係数変更の整合

## Implementation notes

二つの自然同型を第1章のモデルで合成し、sort ごとの評価で比較する。
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace SHIGURE.Transport
open PolynomialRealizations (LocallyFreePolynomialModels)
open PolynomialRealizations.LocallyFreePolynomialModels

variable {X Y W : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (i : Interpretation S T) (f : Y ⟶ X)

/-- 定理14.2の二つの自然同型の整合。各テストで交換してから元の構造へ送ると、
最初から合成テストで評価した場合の同じモデル射を得る。 -/
theorem polynomial_native_square (q : W ⟶ Y) (A : LocallyFreePolynomialModels X T) :
    eqToHom (pullback_interpretation_native f i A W q) ≫
      i.pullback.map (A.pullbackTestModelIso f W q).hom =
    ((A.interpretationPullback i).pullbackTestModelIso f W q).hom ≫
      eqToHom (A.interpretationPullback_toModel i W (q ≫ f)) := by
  apply Model.hom_ext
  intro s x
  simp only [Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply,
    pullbackTestModelIso_hom_apply, cast_eq]
  rfl

end SHIGURE.Transport
