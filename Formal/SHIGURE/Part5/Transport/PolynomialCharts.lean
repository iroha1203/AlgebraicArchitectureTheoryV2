import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationDegree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationCoefficientTransport

/-!
# 定理14.2　多項式項の翻訳と局所基底の変更

## Implementation notes

第7章の自由表示で、実際の基底同型を第1部の引き戻し関手に通す。
これで翻訳元の基底は各 sort で翻訳先の行列を読むだけで決まる。
有限体上での点ごとの一致からは係数の一致が従わないため、任意の係数代数で
操作を比較した後に普遍入力から係数を取り出す。入力の再添字は変数の位置を保つ。
-/

noncomputable section
universe u
namespace SHIGURE.Transport
open CategoryTheory PolynomialRealizations MvPolynomial

variable {R R' : Type u} [CommRing R] [CommRing R']
  {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ}
  (i : Interpretation S T) (A : NaturalModel R T n) (G : PolynomialBasisFamily R n)

/-- 定理14.2の重なり上の比較。全域操作と量に対する基底同型を引き戻すと、
翻訳項によるモデルにおける基底変更と一致する。 -/
theorem polynomial_interpretation_basis :
    (A.changeBasis G).interpretationPullback i =
      (A.interpretationPullback i).changeBasis (fun s => G (i.onSort s)) := by
  let H : PolynomialBasisFamily R (n ∘ i.onSort) := fun s => G (i.onSort s)
  let e (U : Type u) [CommRing U] [Algebra R U] :
      (A.changeBasis G).evaluate U ⟶ A.evaluate U :=
    ObjectProperty.homMk (A.val.changeBasisInverse G U)
  apply Subtype.ext
  apply NaturalStructure.eq_of_operations_eq
  · intro U _ _ f xs
    let s := (S.signature.totalArity f).output
    let y := (i.pullback.obj ((A.changeBasis G).evaluate U)).obj.total f xs
    have h := (i.pullback.map (e U)).hom.total_comm f xs
    change H.natural.app U s y =
      (i.pullback.obj (A.evaluate U)).obj.total f (xs.map (H.natural.app U)) at h
    exact (H.inverse_apply U s y).symm.trans (congrArg (H⁻¹.natural.app U s) h)
  · intro U _ _ q xs
    let s := (S.signature.quantityArity q).output
    let y := (i.pullback.obj ((A.changeBasis G).evaluate U)).obj.quantity q xs
    have h := (i.pullback.map (e U)).hom.quantity_comm q xs
    change H.natural.app U s y =
      (i.pullback.obj (A.evaluate U)).obj.quantity q (xs.map (H.natural.app U)) at h
    exact (H.inverse_apply U s y).symm.trans (congrArg (H⁻¹.natural.app U s) h)

/-- 定理14.2の次数条件。逆行列にも線形代入の次数評価を適用し、
相殺を含む翻訳項の実際の次数上界が基底に依存しないことを示す。 -/
theorem polynomial_translation_degree_basis_iff (d : PrimitiveDegreeBounds S.signature) :
    TranslationDegreeAt i (A.changeBasis G) d ↔ TranslationDegreeAt i A d := by
  rw [← NaturalModel.interpretationPullback_hasDegreeBounds_iff,
    ← NaturalModel.interpretationPullback_hasDegreeBounds_iff, polynomial_interpretation_basis]
  let H : PolynomialBasisFamily R (n ∘ i.onSort) := fun s => G (i.onSort s)
  let B := (A.interpretationPullback i).val
  change (B.changeBasis H).HasDegreeBounds d ↔ B.HasDegreeBounds d
  refine ⟨fun h => ?_, B.changeBasis_hasDegreeBounds H d⟩
  have inv := (B.changeBasis H).changeBasis_hasDegreeBounds H⁻¹ d h
  rwa [NaturalStructure.changeBasis_mul, mul_inv_cancel, NaturalStructure.changeBasis_one] at inv

/-- 定理14.2の自由表示。基底と係数を先に変えた後の翻訳と、翻訳後の
各原始多項式に基底代入を行ってから環射を施した全係数の族が一致する。 -/
theorem polynomial_chart_coefficients (b : R →+* R') :
    (((A.baseChange b).changeBasis (PolynomialBasisFamily.mapRing b G)).interpretationPullback i).val.coefficients =
      ((A.interpretationPullback i).changeBasis (fun s => G (i.onSort s))).val.coefficients.map b := by
  rw [← NaturalModel.changeBasis_baseChange,
    NaturalModel.interpretationPullback_coefficients_baseChange, polynomial_interpretation_basis]

/-- 定理14.2の項代入を各出力座標で展開する。基底による線形代入、
変数の位置の変更、出力の線形結合をすべて元の環で計算してよい。 -/
theorem polynomial_chart_term (b : R →+* R')
    {Γ : List S.signature.SortType} {s : S.signature.SortType}
    (t : Term S.signature Γ s) (j : Fin (n (i.onSort s))) :
    let H : PolynomialBasisFamily R (n ∘ i.onSort) := fun r => G (i.onSort r)
    (((A.baseChange b).changeBasis (PolynomialBasisFamily.mapRing b G)).interpretationPullback i).val.termPolynomial t j =
      MvPolynomial.map b (∑ k, C (H⁻¹ s j k) * bind₁ (H.linearSubstitution Γ)
        (rename (restrictionInputEquiv i.onSort n Γ).symm
          (A.val.termPolynomial (i.translation.term t) k))) := by
  intro H
  rw [← NaturalModel.changeBasis_baseChange, NaturalModel.interpretationPullback_baseChange,
    polynomial_interpretation_basis]
  change (((A.interpretationPullback i).val.changeBasis H).baseChange b).termPolynomial t j = _
  rw [NaturalStructure.termPolynomial_baseChange, NaturalStructure.termPolynomial_changeBasis]
  simp only [NaturalModel.interpretationPullback_termPolynomial]

/-- 定理14.2の多項式恒等式。任意の等式が変更後の全係数代数で成り立つ
必要十分条件を、元の表示の翻訳後の残差の各係数が環射で消えることとして与える。 -/
theorem polynomial_chart_law_iff (b : R →+* R') (E : ActualPolynomialEquation S.signature) :
    (∀ (U : Type u) [CommRing U] [Algebra R' U],
      E.toLaw.Holds ((((A.baseChange b).changeBasis
        (PolynomialBasisFamily.mapRing b G)).interpretationPullback i).val.toStructure U)) ↔
    ∀ j m, b (coeff m (E.residual
      ((A.interpretationPullback i).changeBasis (fun s => G (i.onSort s))).val j)) = 0 := by
  rw [E.holds_all_iff_coeff_zero, ← NaturalModel.changeBasis_baseChange,
    NaturalModel.interpretationPullback_baseChange, polynomial_interpretation_basis]
  let B := ((A.interpretationPullback i).changeBasis (fun s => G (i.onSort s))).val
  change (∀ j m, coeff m (E.residual (B.baseChange b) j) = 0) ↔ _
  simp only [ActualPolynomialEquation.residual_coeff_baseChange, B]

/-- 環値残差を指定した入力で計算する。基底を取り直して翻訳した各成分で、
元の残差の環射による像は、写した入力における変更後の残差と一致する。 -/
theorem polynomial_chart_residual (b : R →+* R') (E : ActualPolynomialEquation S.signature)
    (j : Fin (n (i.onSort E.result))) (x : InputCoordinate (n ∘ i.onSort) E.context → R) :
    eval (b ∘ x) (E.residual (((A.baseChange b).changeBasis
        (PolynomialBasisFamily.mapRing b G)).interpretationPullback i).val j) =
      b (eval x (E.residual
        ((A.interpretationPullback i).changeBasis (fun s => G (i.onSort s))).val j)) := by
  rw [← NaturalModel.changeBasis_baseChange, NaturalModel.interpretationPullback_baseChange,
    polynomial_interpretation_basis]
  let B := ((A.interpretationPullback i).changeBasis (fun s => G (i.onSort s))).val
  change eval (b ∘ x) (E.residual (B.baseChange b) j) = b (eval x (E.residual B j))
  rw [ActualPolynomialEquation.residual_baseChange, MvPolynomial.eval_map, MvPolynomial.eval₂_comp]

end SHIGURE.Transport
