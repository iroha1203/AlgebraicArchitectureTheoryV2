import Formal.SHIGURE.Part5.Transport.ExactNative
import Mathlib.Logic.Equiv.Set

/-!
# 構成14.4 と定理14.5　実現の担体の選び直し

## Implementation notes

名前の読み替えの後、同じ署名上で各担体の同型を指定する。関係と定義域は
逆写像による逆像で定める。これによって部分操作の入力を元の定義域へ直接戻せる。
順写像による像との一致は入力の同型から示す。量の出力にも指定した担体同型を
作用させ、固定した値対象との同定は値の宣言を備えた底で扱う。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Native

section Inputs

variable {S : Type u} {A Y : S → Type u} (t : ∀ s, A s ≃ Y s) (Γ : List S)

/-- 構成14.4 の入力型ごとの直積の同型。空文脈や重複した sort も許す。 -/
def changeInputs : Assignment A Γ ≃ Assignment Y Γ where
  toFun := Assignment.map (fun s => t s)
  invFun := Assignment.map (fun s => (t s).symm)
  left_inv x := Assignment.ext fun {s} i => (t s).symm_apply_apply (x i)
  right_inv y := Assignment.ext fun {s} i => (t s).apply_symm_apply (y i)

/-- 入力の座標変更を変数ごとに計算する。 -/
theorem changeInputs_apply (x : Assignment A Γ) {s : S} (i : Var Γ s) :
    changeInputs t Γ x i = t s (x i) := rfl

/-- 逆向きにも各変数に対応する担体の逆写像を使う。 -/
theorem changeInputs_symm_apply (y : Assignment Y Γ) {s : S} (i : Var Γ s) :
    (changeInputs t Γ).symm y i = (t s).symm (y i) := rfl

end Inputs

section Conjugation

variable {K : Signature.{u}} (A : Structure K) (Y : K.SortType → Type u)
    (t : ∀ s, A.carrier s ≃ Y s)

/-- 構成14.4 の原始宣言の共役。部分操作の値は逆像の元に対してのみ計算する。 -/
private def conjugate : Structure K where
  carrier := Y
  total f y := t _ (A.total f ((changeInputs t _).symm y))
  relation r := (changeInputs t _).symm ⁻¹' A.relation r
  partialDomain p := (changeInputs t _).symm ⁻¹' A.partialDomain p
  partialValue p y := t _ (A.partialValue p ⟨(changeInputs t _).symm y.val, y.property⟩)
  quantity q y := t _ (A.quantity q ((changeInputs t _).symm y))

/-- 定理14.5 の構造同型の順方向。各入力の往復を消去する。 -/
private def forwardCoord : StructureMap A (conjugate A Y t) where
  onSort s := t s
  total_comm f x :=
    congrArg (t _) (congrArg (A.total f) ((changeInputs t _).symm_apply_apply x).symm)
  relation_mem r x h := by
    change (changeInputs t _).symm (changeInputs t _ x) ∈ A.relation r
    rwa [Equiv.symm_apply_apply]
  partial_mem p x h := by
    change (changeInputs t _).symm (changeInputs t _ x) ∈ A.partialDomain p
    rwa [Equiv.symm_apply_apply]
  partial_comm p x :=
    congrArg (t _) (congrArg (A.partialValue p)
      (Subtype.ext ((changeInputs t _).symm_apply_apply x.val).symm))
  quantity_comm q x :=
    congrArg (t _) (congrArg (A.quantity q) ((changeInputs t _).symm_apply_apply x).symm)

/-- 定理14.5 の構造同型の逆方向。各出力の往復を消去する。 -/
private def backwardCoord : StructureMap (conjugate A Y t) A where
  onSort s := (t s).symm
  total_comm _ _ := (t _).symm_apply_apply _
  relation_mem _ _ h := h
  partial_mem _ _ h := h
  partial_comm _ _ := (t _).symm_apply_apply _
  quantity_comm _ _ := (t _).symm_apply_apply _

/-- 第1章の Law 充足の輸送に使う構造同型。 -/
private def conjugateIso : A ≅ conjugate A Y t where
  hom := forwardCoord A Y t
  inv := backwardCoord A Y t
  hom_inv_id := StructureMap.ext fun s x => (t s).symm_apply_apply x
  inv_hom_id := StructureMap.ext fun s y => (t s).apply_symm_apply y

end Conjugation

variable {I : Type u} (X : Native I) (Y : X.lang.P.signature.SortType → Type u)
    (t : ∀ s, X.model.obj.carrier s ≃ Y s)

/-- 構成14.4 の座標変更。定理14.5 の必須 Law の充足を構造同型から得る。 -/
def change : Native I where
  lang := X.lang
  model := ⟨conjugate X.model.obj Y t,
    fun i => Structure.law_holds_of_iso (conjugateIso X.model.obj Y t) (X.model.property i)⟩

/-- 定理14.5 で使う Law の保存と反映は、必須と指定したもの以外でも成り立つ。 -/
theorem change_law_iff (l : Law X.lang.P.signature) :
    l.Holds (change X Y t).model.obj ↔ l.Holds X.model.obj :=
  ⟨Structure.law_holds_of_iso (conjugateIso X.model.obj Y t).symm,
    Structure.law_holds_of_iso (conjugateIso X.model.obj Y t)⟩

/-- 構成14.4 の全域操作の共役式。 -/
theorem change_total (f : X.lang.P.signature.Total)
    (y : Assignment Y (X.lang.P.signature.totalArity f).inputs) :
    (change X Y t).model.obj.total f y =
      t _ (X.model.obj.total f ((changeInputs t _).symm y)) := rfl

/-- 構成14.4 の関係は入力の同型による像と一致する。 -/
theorem change_relation (r : X.lang.P.signature.Rel) :
    (change X Y t).model.obj.relation r = changeInputs t _ '' X.model.obj.relation r :=
  ((changeInputs t _).image_eq_preimage_symm (X.model.obj.relation r)).symm

/-- 構成14.4 の部分操作の定義域も入力の同型による像である。 -/
theorem change_partialDomain (p : X.lang.P.signature.Partial) :
    (change X Y t).model.obj.partialDomain p = changeInputs t _ '' X.model.obj.partialDomain p :=
  ((changeInputs t _).image_eq_preimage_symm (X.model.obj.partialDomain p)).symm

/-- 構成14.4 の部分操作の定義域上での共役式。 -/
theorem change_partialValue (p : X.lang.P.signature.Partial)
    (y : (change X Y t).model.obj.partialDomain p) :
    (change X Y t).model.obj.partialValue p y =
      t _ (X.model.obj.partialValue p ⟨(changeInputs t _).symm y.val, y.property⟩) := rfl

/-- 構成14.4 の量の共役式。出力にはその値 sort の同型を用いる。 -/
theorem change_quantity (q : X.lang.P.signature.Quantity)
    (y : Assignment Y (X.lang.P.signature.quantityArity q).inputs) :
    (change X Y t).model.obj.quantity q y =
      t _ (X.model.obj.quantity q ((changeInputs t _).symm y)) := rfl

/-- 構成14.4 の標準的な表示と担体を選び直した表示との同型。 -/
def changeIso : X ≅ change X Y t where
  hom := ⟨𝟙 X.lang, overId (forwardCoord X.model.obj Y t)⟩
  inv := ⟨𝟙 X.lang, overId (backwardCoord X.model.obj Y t)⟩
  hom_inv_id := by
    refine Hom.ext rfl ?_
    intro s x
    rw [comp_apply, id_apply]
    change HEq ((overId (backwardCoord X.model.obj Y t)).onSort s
      ((overId (forwardCoord X.model.obj Y t)).onSort s x)) x
    rw [overId_apply, overId_apply]
    exact heq_of_eq ((t s).symm_apply_apply x)
  inv_hom_id := by
    refine Hom.ext rfl ?_
    intro s y
    rw [comp_apply, id_apply]
    change HEq ((overId (forwardCoord X.model.obj Y t)).onSort s
      ((overId (backwardCoord X.model.obj Y t)).onSort s y)) y
    rw [overId_apply, overId_apply]
    exact heq_of_eq ((t s).apply_symm_apply y)

/-- 座標変更の順方向では宣言名を保つ。 -/
theorem changeIso_hom_lang : (changeIso X Y t).hom.lang = 𝟙 X.lang := rfl

/-- 座標変更の逆方向でも宣言名を保つ。 -/
theorem changeIso_inv_lang : (changeIso X Y t).inv.lang = 𝟙 X.lang := rfl

/-- 座標変更の標準射は各 sort で指定した同型に作用が一致する。 -/
theorem changeIso_hom_apply (s : X.lang.P.signature.SortType) (x : X.model.obj.carrier s) :
    (changeIso X Y t).hom.state.onSort s x = t s x :=
  overId_apply (forwardCoord X.model.obj Y t) s x

/-- 座標変更の逆射は各 sort で指定した逆写像を適用する。 -/
theorem changeIso_inv_apply (s : X.lang.P.signature.SortType) (y : Y s) :
    (changeIso X Y t).inv.state.onSort s y = (t s).symm y :=
  overId_apply (backwardCoord X.model.obj Y t) s y

end SHIGURE.Transport.Exact.Native
