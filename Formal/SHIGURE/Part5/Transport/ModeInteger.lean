import Formal.SHIGURE.Part5.Transport.ModeSquare
import Formal.SHIGURE.Part5.Transport.TensorValueExample
import Formal.SHIGURE.Part5.Transport.TensorObservation
import Mathlib.CategoryTheory.SingleObj

/-!
# 構成14.4　整数値の量を持つテンソル実現

## Implementation notes

一つの量の値を、加法などの演算を指定していない観測対象に読み出す。
許可圏は観測値の全ての自己写像を持つ。理論と係数 ℤ を固定し、
値が変わっても元の実現は第7章のテンソル Law のモデルに保つ。
-/

open CategoryTheory
open SHIGURE.SemanticChanges.TensorTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Integer

/-- 整数入力から整数を読む量のテンソル理論。 -/
def theory : Presentation ℤ where
  signature := quantitySignature
  fullDomain := ⟨inferInstanceAs (IsEmpty Empty),inferInstanceAs (IsEmpty Empty)⟩
  LawName := Unit
  law _ := equation (.quantity ()) (.quantity ())

/-- 指定した量のモデル。 -/
def model : Models theory ℤ := ⟨integerQuantity,fun _ => rfl⟩

/-- 入力と値を読む際に使う正の Law。 -/
def written : PrimitivePresentation.{0} where
  signature := quantitySignature
  laws := ⟨Unit, fun _ => ⟨[()], .truth, .atom (.eq .here .here)⟩, fun _ => .required⟩
  derived _ h := by cases h

/-- 宣言には量そのものを含めず、その出力の sort のみを取る。 -/
def value : Signature.{0} where
  SortType := Unit
  Total := Empty
  Partial := Empty
  Quantity := Empty
  Rel := Empty
  totalArity := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim
  relInputs := Empty.elim

/-- 量の出力 sort の包含。 -/
def embed : Subsignature value quantitySignature where
  val := {
    onSort := id
    onTotal := id
    onQuantity := Empty.elim
    onPartial := id
    onRel := id
    totalArity := fun t => nomatch t
    partialArity := fun t => nomatch t
    quantityArity := fun t => nomatch t
    relInputs := fun t => nomatch t }
  property := ⟨Function.injective_id,Function.injective_id,Function.injective_id,
    Function.injective_id,by intro t; exact nomatch t⟩

/-- 観測前の原始的な構造。 -/
abbrev raw := (tensorRead theory (CommAlgCat.of ℤ ℤ)).obj model

/-- 測定する唯一の事実を量の宣言に指定する。 -/
def base : Base (fun _ : Empty => ℤ) where
  lang := ⟨written,fun _ => rfl,value,embed,Empty.elim,fun _ => (),fun _ => rfl,
    Unit,fun _ => .quantity ()⟩
  data := embed.val.restrict raw
  fixed i := nomatch i

/-- 値対象は演算を持たないため、任意の写像で読み出せる。 -/
def act (f : Function.End ℤ) : StructureMap base.data base.data where
  onSort _ := f
  total_comm t := nomatch t
  quantity_comm t := nomatch t
  relation_mem t := nomatch t
  partial_mem t := nomatch t
  partial_comm t := nomatch t

/-- 観測対象への作用に対応する底射。 -/
def arrow (f : Function.End ℤ) : base ⟶ base :=
  ⟨Vocabulary.identity base.lang,overId (act f),fun i => nomatch i⟩

/-- 観測値の自己写像を許す小圏。 -/
abbrev Index := SingleObj (Function.End ℤ)

/-- 観測の変更を宣言と値の対応に送る。 -/
def bases : Index ⥤ Base (fun _ : Empty => ℤ) where
  obj _ := base
  map f := arrow f
  map_id _ := by
    refine Base.Hom.ext rfl ?_
    intro s x
    exact (heq_of_eq (overId_apply (act 1) s x)).trans
      (heq_of_eq (overId_apply (StructureMap.id base.data) s x).symm)
  map_comp f g := by
    refine Base.Hom.ext rfl ?_
    intro s x
    rw [Base.comp_apply]
    change HEq ((overId (act (f ≫ g))).onSort s x)
      ((overId (act g)).onSort s ((overId (act f)).onSort s x))
    simp only [overId_apply]
    rfl

/-- 理論も係数も同一のままにする行。 -/
abbrev models : Indexᵒᵖ ⥤ Cat := (CategoryTheory.Functor.const _).obj (Cat.of (Models theory ℤ))

/-- 設定7.1 の実モデルの評価を共通の構成に渡す。 -/
def row : Row bases models where
  read _ := tensorRead theory (CommAlgCat.of ℤ ℤ)
  holds _ _ _ _ _ := rfl
  square _ := restrict_id (tensorRead theory (CommAlgCat.of ℤ ℤ))

end SHIGURE.Transport.Exact.Integer
