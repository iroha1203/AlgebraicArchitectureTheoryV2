import Formal.SHIGURE.Part5.Transport.PolynomialSquare
import Formal.SHIGURE.Part5.Transport.ObservedInterchange
import Formal.SHIGURE.Part5.Transport.Reflection

/-!
# 定理14.2　多項式方式での観測と係数付き恒等式

## Implementation notes

各テスト上で交換同型・元の構造との比較・加群の合成同型を順に用いる。
合成テストで同じ値を読むために、入力と出力の両方に最後の同型を作用させる。
理論変更と引き戻しによるテスト上のモデルの同定には第7章の
pullback_interpretation_native を用いる。
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace SHIGURE.Transport
open PolynomialRealizations RealizationFamilies
open PolynomialRealizations.LocallyFreePolynomialModels

variable {X Y W : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (i : Interpretation S T) (f : Y ⟶ X) (q : W ⟶ Y) (A : LocallyFreePolynomialModels X T)

/-- 定理14.2の交換同型を、翻訳項を読む合成テストまで運ぶ。 -/
def polynomialTestIso :
    ((A.interpretationPullback i).pullback f).str.toStructure W q ≅
      i.pullbackStructure (A.str.toStructure W (q ≫ f)) (A.toModel W (q ≫ f)).property :=
  S.modelProperty.ι.mapIso
    (eqToIso (pullback_interpretation_native f i A W q) ≪≫
      i.pullback.mapIso (A.pullbackTestModelIso f W q))

/-- 実際の状態写像は翻訳先の sort の引き戻しの合成同型である。 -/
theorem polynomial_test_apply (s : S.signature.SortType) (x) :
    (polynomialTestIso i f q A).hom.onSort s x =
      x ≫ (Scheme.Modules.pullbackComp q f).hom.app (A.str.carrier (i.onSort s)) := by
  change (eqToHom (pullback_interpretation_native f i A W q) ≫
    i.pullback.map (A.pullbackTestModelIso f W q).hom).hom.onSort s x = _
  rw [polynomial_native_square]
  simp only [Model.comp_apply, Model.eqToHom_apply, cast_eq, pullbackTestModelIso_hom_apply]
  rfl

/-- 全域操作と量の値グラフの保存反映。合成テストで翻訳項全体を評価する。 -/
theorem polynomial_graph_iff (op : Operation S.signature)
    (x : Assignment (((A.interpretationPullback i).pullback f).str.toStructure W q).carrier
      op.arity.inputs) (y : (((A.interpretationPullback i).pullback f).str.toStructure W q).carrier
      op.arity.output) :
    (((A.interpretationPullback i).pullback f).str.toStructure W q).Graph op x y ↔
      (i.translation.operation op).Evaluates (A.str.toStructure W (q ≫ f))
        (i.mapStates (polynomialTestIso i f q A).hom x)
        (y ≫ (Scheme.Modules.pullbackComp q f).hom.app (A.str.carrier (i.onSort op.arity.output))) := by
  refine (graph_iff i (polynomialTestIso i f q A) op x y).trans ?_
  exact iff_of_eq (congrArg ((i.translation.operation op).Evaluates
    (A.str.toStructure W (q ≫ f)) (i.mapStates (polynomialTestIso i f q A).hom x))
    (polynomial_test_apply i f q A _ y))

/-- 選んだ Law の前件と結論をそれぞれの入力で比較できる。 -/
theorem polynomial_formula_iff {Δ : List S.signature.SortType} (p : Formula S.signature Δ)
    (x : Assignment (((A.interpretationPullback i).pullback f).str.toStructure W q).carrier Δ) :
    p.Holds (((A.interpretationPullback i).pullback f).str.toStructure W q) x ↔
      (i.translation.formula p).Holds (A.str.toStructure W (q ≫ f))
        (i.mapStates (polynomialTestIso i f q A).hom x) :=
  formula_iff i (polynomialTestIso i f q A) p x

/-- 定理14.2の観測比較を設定7.1の理論射の商に沿って取り出す。 -/
theorem polynomial_atom_interchange {P Q : PolynomialRealizations.PolynomialTheory.{u}}
    (j : Interpretation P.obj Q.obj) :
    interchangeAtoms schemeCoefficientFamily f.op
        (ObjectProperty.homMk (Theory.ofInterpretation j) : P ⟶ Q)
        (evaluate W q ⋙ P.obj.modelProperty.ι) =
      Functor.isoWhiskerRight (eqToIso (interpretation_coefficient_square f j))
        ((evaluate W q ⋙ P.obj.modelProperty.ι) ⋙ evaluationAtoms P.obj.signature) :=
  congrArg (fun e => Functor.isoWhiskerRight e
    ((evaluate W q ⋙ P.obj.modelProperty.ι) ⋙ evaluationAtoms P.obj.signature))
    (polynomial_family f (P := P) (Q := Q) j)

/-- 設定7.1で観測した任意の Atom を交換してから合成テストで読む射は、
元の構造へ先に送ったときの射と入力・宣言・値のすべてで一致する。 -/
theorem polynomial_atoms {P Q : PolynomialRealizations.PolynomialTheory.{u}}
    (j : Interpretation P.obj Q.obj) (B : LocallyFreePolynomialModels X Q.obj)
    (a : EvaluationAtom (((B.interpretationPullback j).pullback f).str.toStructure W q)) :
    let H := P.obj.modelProperty.ι ⋙ evaluationAtoms P.obj.signature
    H.map (eqToHom (pullback_interpretation_native f j B W q) ≫
        j.pullback.map (B.pullbackTestModelIso f W q).hom) a =
      H.map (((B.interpretationPullback j).pullbackTestModelIso f W q).hom ≫
        eqToHom (B.interpretationPullback_toModel j W (q ≫ f))) a := by
  intro H
  exact ConcreteCategory.congr_hom (congrArg H.map (polynomial_native_square j f q B)) a

end SHIGURE.Transport
