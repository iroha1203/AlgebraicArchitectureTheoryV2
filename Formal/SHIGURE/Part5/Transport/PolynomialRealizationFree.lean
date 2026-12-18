import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalCoefficientFamily

/-!
# 定理14.2　元の有限自由加群上の多項式モデルの実現

## Implementation notes

自由表示では、元のモデルが全ての基礎環代数で操作・量を与える。
実現関手には構造射に沿う第7章の係数変更を使う。実現後の全ての係数代数を
合成によって元の環の代数と見なし、指定した入力と出力の成分を照合する。
一つの環での点だけでは多項式の恒等式を検出できない場合がある。
-/

noncomputable section
universe u
open CategoryTheory
namespace SHIGURE.Transport
open PolynomialRealizations

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S T : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (i : Interpretation S T)

/-- 定理14.2の有限自由表示での比較。元の構造を引き戻してから実現しても、
実現後に引き戻しても、比較は各係数代数の全ての成分を固定する。 -/
theorem polynomial_free_realization_apply (A : NaturalModels k T)
    (U : Type u) [CommRing U] [Algebra R U] (s : S.signature.SortType)
    (x : Fin (A.1 (i.onSort s)) → U) :
    ((eqToIso (interpretation_coefficient_square i (algebraMap k R))).hom.app A).val.app U s x =
      x := by
  simp only [eqToIso.hom, eqToHom_app, NaturalModels.eqToHom_apply]
  rfl

/-- 元の加群からの実現を全係数代数で検査する。実現の自然同型に続いて
定理2.4の引き戻しへ移ると、元のモデルで合成代数を用いた場合と同じ射になる。 -/
theorem polynomial_free_realization_test (A : NaturalModels k T)
    (U : Type u) [CommRing U] [Algebra R U] :
    letI : Algebra k U := Algebra.compHom U (algebraMap k R)
    (NaturalModels.evaluate (R := R) U).map
        ((eqToIso (interpretation_coefficient_square i (algebraMap k R))).hom.app A) ≫
      eqToHom ((A.2.baseChange (algebraMap k R)).interpretationPullback_evaluate i U) =
      eqToHom (A.2.interpretationPullback_evaluate i U) := by
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]

end SHIGURE.Transport
