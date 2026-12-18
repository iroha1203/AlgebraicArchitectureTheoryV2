import Formal.SHIGURE.Part5.Transport.ModeDomainComposition
import Formal.SHIGURE.Part2.Families.SignatureRenameEvaluation

/-!
# 構成14.4　指定定義域付きモデルの理論引き戻し

## Implementation notes

指定部分加群への所属や部分操作のグラフを使う正の Law と、
テンソル式の線形写像としての等式を同時に課す。
式の集合には導出された式を含めてよい。後者の名前変更には第4章の
式の評価との比較を、前者には底射の導出可能性を使う。
-/

open CategoryTheory
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.DomainTest
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {S T V : Signature.{u}}

/-- 全域の原始名の読み替えも実際の線形構造から得る。 -/
theorem total (n : SignatureNames S T) (A : TensorStructure k T) :
    TensorTerm.nativeStructure (structurePullback (.ofNames n) A) =
      n.restrict (TensorTerm.nativeStructure A) :=
  (congrArg TensorTerm.nativeStructure (structurePullback_ofNames n A)).trans
    (TensorTest.native_restrict n A)

/-- 指定された部分加群を保つ射は担体写像で決まる。 -/
private theorem arrow {A B C D : Diagrams k S} {f : A ⟶ B} {g : C ⟶ D}
    (a : A = C) (b : B = D) (h : HEq f.val g.val) : HEq f g := by
  subst C D
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

/-- 原始対応の恒等射は全ての線形射を固定する。 -/
theorem pull_id : domainPullback (ofNames (k := k) (.identity S)) = 𝟭 (Diagrams k S) :=
  Functor.hext identity fun A B _ => arrow (identity A) (identity B) HEq.rfl

/-- 原始対応の合成は全ての線形射でも逐次的引き戻しに一致する。 -/
theorem pull_comp (n : SignatureNames S T) (m : SignatureNames T V) :
    domainPullback (ofNames (k := k) m) ⋙ domainPullback (ofNames n) =
    domainPullback (ofNames (m.comp n)) :=
  Functor.hext (composition n m) fun A B _ => arrow (composition n m A) (composition n m B) HEq.rfl

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (L : ∀ a, Set (TensorLaw k (r.obj a).lang.P.signature))

/-- テンソル式の族への許可解釈の条件。固定係数で全ての翻訳式を含む。 -/
abbrev Permitted :=
  ∀ {a b} (f : a ⟶ b) (l : TensorLaw k (r.obj a).lang.P.signature), l ∈ L a →
    l.rename (r.map f).lang.names ∈ L b

/-- 正の Law とテンソル式の両方で切り出す充満部分圏。 -/
def valid (a : J) : ObjectProperty (Diagrams k (r.obj a).lang.P.signature) :=
  fun A => (r.obj a).lang.P.theory.Holds (tensorDomainStructure A) ∧
    ∀ l ∈ L a, l.holds A.toTensorStructure

variable (d : Permitted r L) {a b : J}

/-- 名前による引き戻しの後、指定部分加群を含む構造で全必須 Law が成り立つ。 -/
def pull (f : a ⟶ b) : (valid r L b).FullSubcategory ⥤ (valid r L a).FullSubcategory :=
  (valid r L a).lift ((valid r L b).ι ⋙ domainPullback (ofNames (r.map f).lang.names)) (by
    intro A
    let n := (r.map f).lang.names
    let B : Model (r.obj b).lang.P.theory := ⟨tensorDomainStructure A.obj,A.property.1⟩
    constructor
    · change (r.obj a).lang.P.theory.Holds (tensorDomainStructure (domainStructure (ofNames n) A.obj))
      rw [read_restrict n A.obj (total n A.obj.toTensorStructure)]
      rw [← n.toInterpretation_pullback_obj_restrict B]
      exact ((interpretation (S := (r.obj a).lang.P.theory) (T := (r.obj b).lang.P.theory)
        n (r.map f).lang.derives).pullback.obj B).property
    · intro l hl
      change l.holds (structurePullback (.ofNames n) A.obj.toTensorStructure)
      rw [structurePullback_ofNames, ← TensorLaw.holds_rename_iff]
      exact A.property.2 _ (d f l hl))

end SHIGURE.Transport.Exact.DomainTest
