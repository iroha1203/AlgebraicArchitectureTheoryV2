import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialContextFamily

/-!
# 定理14.2　有限局所自由多項式実現の比較

## Implementation notes

設定7.1の局所自由モデルは各 sort の階数と全テスト上の Law を保持する。
翻訳で次数が増すため、共通の次数上界を固定せず第7章の独立なモデルの圏を使う。
係数変更を任意のスキーム射に沿って扱い、環射の場合は Spec に制限する。
各テスト上の担体には加群の引き戻しの合成同型が作用する。この写像を残すと、
係数変更後に評価する経路と合成したテストで直接評価する経路を比較できる。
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

/-- 設定7.1の理論射の商と両立する。単位・合成比較にはこの族のものを使える。 -/
theorem polynomial_family {P Q : PolynomialRealizations.PolynomialTheory.{u}}
    (j : Interpretation P.obj Q.obj) :
    schemeCoefficientFamily.interchange f.op
        (ObjectProperty.homMk (Theory.ofInterpretation j) : P ⟶ Q) =
      eqToIso (interpretation_coefficient_square f j) :=
  schemeCoefficientFamily_interchange f.op
    (ObjectProperty.homMk (Theory.ofInterpretation j) : P ⟶ Q)

/-- 交換同型は各引き戻し加群上で恒等となり、階数や局所基底に依存しない。 -/
theorem polynomial_interchange_sort (A : LocallyFreePolynomialModels X T)
    (s : S.signature.SortType) :
    ((eqToIso (interpretation_coefficient_square f i)).hom.app A).onSort s =
      𝟙 ((Scheme.Modules.pullback f).obj (A.str.carrier (i.onSort s))) := by
  simp only [eqToIso.hom, eqToHom_app, eqToHom_onSort]
  rfl

/-- 定理14.2の環射の比較。テストの合成にはこの Spec の射を用いる。 -/
def polynomialRing {R R' : Type u} [CommRing R] [CommRing R'] (b : R →+* R') :
    interpretationPullbackFunctor (X := Spec (CommRingCat.of R)) i ⋙
        pullbackFunctor (Spec.map (CommRingCat.ofHom b)) ≅
      pullbackFunctor (Spec.map (CommRingCat.ofHom b)) ⋙
        interpretationPullbackFunctor (X := Spec (CommRingCat.of R')) i :=
  eqToIso (interpretation_coefficient_square (Spec.map (CommRingCat.ofHom b)) i)


/-- 関手の同定によって送られた点は元の点と異種等式で比較できる。 -/
private theorem model_transport {C : Type*} [Category* C] {P : Theory.{u}}
    {F G : C ⥤ Model P} (e : F = G) (A : C) (s : P.signature.SortType)
    (x : (F.obj A).obj.carrier s) :
    HEq (((eqToIso e).hom.app A).hom.onSort s x) x := by
  cases e
  exact HEq.rfl

/-- 元の構造との自然同型は第7章の関手等式に eqToIso を適用し、、翻訳先での入力位置と値をそのまま使う。 -/
theorem polynomial_native_apply (q : W ⟶ X) (A : LocallyFreePolynomialModels X T)
    (s : S.signature.SortType) (x) :
    ((eqToIso (interpretationPullbackFunctor_evaluate i W q)).hom.app A).hom.onSort s x = x :=
  eq_of_heq (model_transport (interpretationPullbackFunctor_evaluate i W q) A s x)

/-- 係数変更とテストを合成する同型は任意の局所自由モデル射に自然である。 -/
def polynomialTestChange (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (q : W ⟶ Y) :
    pullbackFunctor (T := T) f ⋙ evaluate W q ≅ evaluate W (q ≫ f) :=
  NatIso.ofComponents (fun A => A.pullbackTestModelIso f W q) (by
    intro A B h
    apply Model.hom_ext
    intro s x
    rw [Model.comp_apply, Model.comp_apply]
    change (x ≫ (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map (h.onSort s))) ≫
        (Scheme.Modules.pullbackComp q f).hom.app (B.str.carrier s) =
      (x ≫ (Scheme.Modules.pullbackComp q f).hom.app (A.str.carrier s)) ≫
        (Scheme.Modules.pullback (q ≫ f)).map (h.onSort s)
    simpa only [Category.assoc] using congrArg (fun k => x ≫ k)
      ((Scheme.Modules.pullbackComp q f).hom.naturality (h.onSort s)))

/-- 係数変更後の評価から合成テストへ移るときの加群上の成分。 -/
theorem polynomial_test_change_apply (q : W ⟶ Y) (A : LocallyFreePolynomialModels X T)
    (s : T.signature.SortType) (x) :
    ((polynomialTestChange f T q).hom.app A).hom.onSort s x =
      x ≫ (Scheme.Modules.pullbackComp q f).hom.app (A.str.carrier s) := rfl

/-- テストで交換同型を読むと、加群の恒等写像による各点の固定が得られる。 -/
theorem polynomial_interchange_apply (q : W ⟶ Y) (A : LocallyFreePolynomialModels X T)
    (s : S.signature.SortType) (x) :
    ((evaluate W q).map ((eqToIso (interpretation_coefficient_square f i)).hom.app A)).hom.onSort s x = x := by
  change x ≫ (Scheme.Modules.pullback q).map (((eqToIso (interpretation_coefficient_square f i)).hom.app A).onSort s) = x
  rw [polynomial_interchange_sort]
  have h := (Scheme.Modules.pullback q).map_id
    ((Scheme.Modules.pullback f).obj (A.str.carrier (i.onSort s)))
  exact (congrArg (fun k => x ≫ k) h).trans (Category.comp_id x)

end SHIGURE.Transport
