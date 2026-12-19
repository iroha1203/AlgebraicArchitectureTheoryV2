import Formal.SHIGURE.Part5.Transport.CompatibilityRow

/-!
# 構成14.10c　多項式意味圏の任意の対象に対する必須法則の表示

## Implementation notes

設定14.9(4) の固定図式には、原始表示の選択を仮定できない。各頂点の既存の法則名を
すべて必須と宣言する。有限な方程式表示を別に選ぶと、任意の理論や元の法則の区別を
失い得る。必須名は部分型になるので、対象の等式を要求せず、名前を付け外しする
解釈と全代数上の恒等線形写像によって全圏の同型を構成する。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open PolynomialTotalTerminals PolynomialIndexedPoints

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported

/-- 設定14.9(4) の宣言制限に使う原始表示。各法則の名前と本文をそのまま使う。 -/
def presentation (T : PolynomialTheory.{u}) : PrimitivePresentation.{u} where
  signature := T.obj.signature
  laws := ⟨T.obj.LawName, T.obj.law, fun _ => .required⟩
  derived _ h := by cases h

/-- 必須名の付与では元の多項式理論に関係記号は加わらない。 -/
instance presentationRelEmpty (T : PolynomialTheory.{u}) :
    IsEmpty (presentation T).signature.Rel := T.property.1

/-- 必須名の付与では元の多項式理論に部分演算は加わらない。 -/
instance presentationPartialEmpty (T : PolynomialTheory.{u}) :
    IsEmpty (presentation T).signature.Partial := T.property.2

/-- 原始表示から読み戻した理論を元の多項式理論圏に取る。 -/
def namedTheory (T : PolynomialTheory.{u}) : PolynomialTheory.{u} :=
  ⟨(presentation T).theory, T.property⟩

/-- 元の法則を同名の必須法則に送る。恒等解釈の導出を対応する必須名で読む。 -/
def tag (T : PolynomialTheory.{u}) : Interpretation T.obj (namedTheory T).obj where
  onSort := id
  translation := Translation.identity T.obj.signature
  total := (Interpretation.identity (namedTheory T).obj).total
  quantity := (Interpretation.identity (namedTheory T).obj).quantity
  partialDefined := (Interpretation.identity (namedTheory T).obj).partialDefined
  definedPartial := (Interpretation.identity (namedTheory T).obj).definedPartial
  preserves l := (Interpretation.identity (namedTheory T).obj).preserves ⟨l, rfl⟩

/-- 必須の証拠を除いた元の名前に恒等解釈の保存導出を適用する。 -/
def untag (T : PolynomialTheory.{u}) : Interpretation (namedTheory T).obj T.obj where
  onSort := id
  translation := Translation.identity T.obj.signature
  total := (Interpretation.identity T.obj).total
  quantity := (Interpretation.identity T.obj).quantity
  partialDefined := (Interpretation.identity T.obj).partialDefined
  definedPartial := (Interpretation.identity T.obj).definedPartial
  preserves l := (Interpretation.identity T.obj).preserves l.val

/-- 元の理論上の往復は恒等翻訳の合成と同じ置換を持つので商で恒等射となる。 -/
theorem tag_untag (T : PolynomialTheory.{u}) :
    Theory.ofInterpretation (tag T) ≫ Theory.ofInterpretation (untag T) = 𝟙 T.obj :=
  (Theory.ofInterpretation_eq_iff ((untag T).comp (tag T)) (Interpretation.identity T.obj)).2
    (Interpretation.Equivalent.of_translation rfl
      (Interpretation.identity T.obj).comp_id.translation_equivalent)

/-- 必須名を持つ理論上でも同じ恒等翻訳の合成則が両解釈の往復を同定する。 -/
theorem untag_tag (T : PolynomialTheory.{u}) :
    Theory.ofInterpretation (untag T) ≫ Theory.ofInterpretation (tag T) = 𝟙 (namedTheory T).obj :=
  (Theory.ofInterpretation_eq_iff ((tag T).comp (untag T))
    (Interpretation.identity (namedTheory T).obj)).2
    (Interpretation.Equivalent.of_translation rfl
      (Interpretation.identity (namedTheory T).obj).comp_id.translation_equivalent)

variable {R : Type u} [CommRing R] (X : TotalCategory (polynomialTotalSemantics R))

/-- 構成14.10c の固定頂点の階数と自然構造を維持し、法則充足だけを必須名で読む。 -/
def named : TotalCategory (polynomialTotalSemantics R) :=
  ⟨namedTheory X.base, ⟨X.fiber.1, ⟨X.fiber.2.val, fun L _ _ l => X.fiber.2.property L l.val⟩⟩⟩

/-- 必須名への解釈上で元のモデルの恒等線形写像が原始演算を保つ。 -/
private def tagChange : NaturalLinearPrimitiveChange (tag X.base) X.fiber.2 (named X).fiber.2 :=
  ⟨(NaturalModels.identity (R := R) (T := X.base.obj) X.fiber).val, fun L _ _ => {
    total := ((NaturalModels.identity (R := R) (T := X.base.obj) X.fiber).property L).total
    quantity := ((NaturalModels.identity (R := R) (T := X.base.obj) X.fiber).property L).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩

/-- 逆向きでも同じ恒等線形写像の原始保存式を元のモデルから得る。 -/
private def untagChange : NaturalLinearPrimitiveChange (untag X.base) (named X).fiber.2 X.fiber.2 :=
  ⟨(NaturalModels.identity (R := R) (T := X.base.obj) X.fiber).val, fun L _ _ => {
    total := ((NaturalModels.identity (R := R) (T := X.base.obj) X.fiber).property L).total
    quantity := ((NaturalModels.identity (R := R) (T := X.base.obj) X.fiber).property L).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩

/-- 必須名への翻訳と原始保存式を合わせた全圏の射。 -/
private def tagHom : X ⟶ named X :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation (tag X.base)),
    naturalChangeHomEquiv (tag X.base) X.fiber.2 (named X).fiber.2 (tagChange X)⟩

/-- 元の法則名へ戻る翻訳と原始保存式を合わせた全圏の射。 -/
private def untagHom : named X ⟶ X :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation (untag X.base)),
    naturalChangeHomEquiv (untag X.base) (named X).fiber.2 X.fiber.2 (untagChange X)⟩

/-- 設定14.9(4) の固定頂点を宣言制限可能な表示と同定する全圏の同型。 -/
def naming : X ≅ named X where
  hom := tagHom X
  inv := untagHom X
  hom_inv_id := by
    apply total_hom_ext
    · exact ObjectProperty.hom_ext _ (tag_untag X.base)
    intro L _ _
    rw [PolynomialIndexedPoints.map_comp, PolynomialIndexedPoints.map_id]
    funext ⟨s, x⟩
    rfl
  inv_hom_id := by
    apply total_hom_ext
    · exact ObjectProperty.hom_ext _ (untag_tag X.base)
    intro L _ _
    rw [PolynomialIndexedPoints.map_comp, PolynomialIndexedPoints.map_id]
    funext ⟨s, x⟩
    rfl

/-- 同型の順方向は全係数代数上で元のソートと全座標を保つ。 -/
theorem naming_hom_points (L : Type u) [CommRing L] [Algebra R L] (p : Points L X) :
    PolynomialIndexedPoints.map L (naming X).hom p = p := by
  cases p
  rfl

/-- 同型の逆方向も全係数代数上で元のソートと全座標を保つ。 -/
theorem naming_inv_points (L : Type u) [CommRing L] [Algebra R L] (p : Points L (named X)) :
    PolynomialIndexedPoints.map L (naming X).inv p = p := by
  cases p
  rfl

end SHIGURE.Transport.Constraint.Compatibility.Supported
