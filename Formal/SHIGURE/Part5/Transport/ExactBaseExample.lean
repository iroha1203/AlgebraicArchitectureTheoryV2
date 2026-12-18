import Formal.SHIGURE.Part5.Transport.ExactComponents

/-!
# 構成14.4　同じ観測対象に対する可逆な値写像と非可逆な値写像

## Implementation notes

状態を観測する一つの量、整数の固定係数 sort、二元の値 sort を使う。
同一の値対象上で二値の反転と定値写像を比較する。後者も底射となる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Sample

/-- 係数と二値の署名。値には一変数の操作を指定する。 -/
def values : Signature.{0} where
  SortType := Bool
  Total := Unit
  Partial := Empty
  Quantity := Empty
  Rel := Empty
  totalArity _ := ⟨[true],true⟩
  partialArity := Empty.elim
  quantityArity := Empty.elim
  relInputs := Empty.elim

/-- 状態 sort を加え、そこから二値を読む。 -/
def symbols : Signature.{0} where
  SortType := Option Bool
  Total := Unit
  Partial := Empty
  Quantity := Unit
  Rel := Empty
  totalArity _ := ⟨[some true],some true⟩
  partialArity := Empty.elim
  quantityArity _ := ⟨[none],some true⟩
  relInputs := Empty.elim

/-- 量の値に対する反射律を必須 Law として記録する。 -/
def presentation : PrimitivePresentation.{0} where
  signature := symbols
  laws := ⟨Unit, fun _ => ⟨[some true], .truth, .atom (.eq .here .here)⟩, fun _ => .required⟩
  derived _ h := by cases h

/-- 値の署名の包含。 -/
def inclusion : Subsignature values symbols where
  val := {
    onSort := some
    onTotal := id
    onRel := Empty.elim
    onPartial := Empty.elim
    onQuantity := Empty.elim
    totalArity := fun _ => rfl
    relInputs := fun r => nomatch r
    partialArity := fun p => nomatch p
    quantityArity := fun q => nomatch q }
  property := ⟨fun _ _ h => Option.some.inj h, Function.injective_id,
    (by intro r; exact nomatch r), (by intro p; exact nomatch p), (by intro q; exact nomatch q)⟩

/-- 偽の位置に整数、真の位置に二値を置く。 -/
def carrier : Bool → Type
  | false => ℤ
  | true => Bool

/-- 一変数操作を恒等写像と解釈する値対象。 -/
def data : Structure values where
  carrier := carrier
  total _ x := x .here
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- 一つの量の値グラフを読む底。 -/
def base : Base (fun _ : Unit => ℤ) where
  lang := ⟨presentation, fun _ => rfl, values, inclusion, fun _ => false, fun _ => true, fun _ => rfl,
    Unit, fun _ => .quantity ()⟩
  data := data
  fixed _ := rfl

/-- 整数には恒等、観測値には任意の関数を適用する。 -/
def recode (f : Bool → Bool) : StructureMap data data where
  onSort
    | false => id
    | true => f
  total_comm _ _ := rfl
  relation_mem r := nomatch r
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  quantity_comm q := nomatch q

/-- 値の再符号化は底射である。 -/
def arrow (f : Bool → Bool) : base ⟶ base where
  lang := Vocabulary.identity base.lang
  w := overId (recode f)
  scalar i x := by rw [overId_apply]; rfl

/-- 二回反転すると整数も観測値も元に戻る。 -/
theorem flip_twice : arrow Bool.not ≫ arrow Bool.not = 𝟙 base := by
    refine Base.Hom.ext rfl ?_
    intro s x
    rw [Base.comp_apply]
    change HEq ((overId (recode Bool.not)).onSort s ((overId (recode Bool.not)).onSort s x))
      ((overId (StructureMap.id data)).onSort s x)
    simp only [overId_apply]
    cases s
    · rfl
    · change HEq (!(!x)) x
      rw [Bool.not_not]

/-- 反転は逆対応も許される完全底射である。 -/
def flip : base ≅ base := ⟨arrow Bool.not, arrow Bool.not, flip_twice, flip_twice⟩

/-- 同じ底でも定値写像では二つの入力を区別できない。 -/
theorem not_exact : ¬ IsIso (arrow (fun _ => false)) := by
  intro h
  have inj := (Base.value_bijective (asIso (arrow (fun _ => false))) true).1
  have h' : (arrow (fun _ => false)).w.onSort true true =
      (arrow (fun _ => false)).w.onSort true false := by
    change (overId (recode (fun _ => false))).onSort true true =
      (overId (recode (fun _ => false))).onSort true false
    rw [overId_apply, overId_apply]
    rfl
  have absurd : true = false := inj h'
  cases absurd

end SHIGURE.Transport.Exact.Sample
