import Formal.SHIGURE.Part5.Transport.SetRelations
import Formal.SHIGURE.Part5.Transport.SetEvaluation

/-!
# 構成14.6b　集合値の標準射と延長

## Implementation notes

生成元からの評価と翻訳との交換により、標準射と商を通る延長の両方で
実際の引き戻しの演算が保存される。源の Law の形は使わない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

variable {S T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (i : Interpretation S T) (A : Model S)

/-- 源の元を生成元の同値類へ送る標準射。 -/
def unit [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial] (eqs : Equations T) : A ⟶ i.pullback.obj (model i A eqs) :=
  ObjectProperty.homMk {
    onSort := image i A
    total_comm f x := (identifies i A (.total f x)).trans
      ((translated_map i (project (closed i A)) (.total f) (x.map (gen i A))).trans
        (translated_total i (model i A eqs) f (x.map (image i A))))
    quantity_comm q x := (identifies i A (.quantity q x)).trans
      ((translated_map i (project (closed i A)) (.quantity q) (x.map (gen i A))).trans
        (translated_quantity i (model i A eqs) q (x.map (image i A))))
    relation_mem r := isEmptyElim r
    partial_mem p := isEmptyElim p
    partial_comm p := isEmptyElim p }

variable {B : Model T} (h : A ⟶ i.pullback.obj B)

/-- 各葉のラベルに源の構造射を適用する。 -/
def values (t) (x : leaves i A t) : B.obj.carrier t := by
  obtain ⟨⟨s,rfl⟩,a⟩ := x
  exact h.hom.onSort s a

/-- 項の評価による自由構造からの延長。 -/
def extend : raw i A ⟶ B.obj := evaluate B.obj (values i A h)

/-- 延長を生成元で計算する。 -/
theorem extend_gen (s) (x : A.obj.carrier s) :
    (extend i A h).onSort _ (gen i A s x) = h.hom.onSort s x :=
  evaluate_generator B.obj (values i A h) _ ⟨⟨s,rfl⟩,x⟩

/-- 生成元の値を読んだ引数列で翻訳を計算する。 -/
private theorem extend_translated (f : Operation S.signature)
    (x : Assignment A.obj.carrier f.arity.inputs) :
    (extend i A h).onSort _ (translated i (raw i A) f (x.map (gen i A))) =
      translated i B.obj f (x.map h.hom.onSort) := by
  rw [translated_map]
  exact congrArg (translated i B.obj f) (Assignment.ext fun v => extend_gen i A h _ (x v))

/-- 目標の Law と翻訳で指定した対を同一視する。 -/
theorem respects (s x y) (e : Relation i A s x y) :
    (extend i A h).onSort s x = (extend i A h).onSort s y := by
  cases e with
  | law l p q e a =>
    have b := B.property l
    rw [e,Law.holds_equality_totalValue_iff] at b
    rw [totalValue_map,totalValue_map]
    exact b _
  | total f a =>
    rw [extend_gen,h.hom.total_comm]
    exact ((extend_translated i A h (.total f) a).trans
      (translated_total i B f (a.map h.hom.onSort))).symm
  | quantity q a =>
    rw [extend_gen,h.hom.quantity_comm]
    exact ((extend_translated i A h (.quantity q) a).trans
      (translated_quantity i B q (a.map h.hom.onSort))).symm

/-- 項の評価を商モデルに降ろす。 -/
def lift (eqs : Equations T) : model i A eqs ⟶ B :=
  ObjectProperty.homMk (factor (extend i A h) (respects i A h))

/-- 商モデルへの生成元の挿入が延長を元の射に戻す。 -/
theorem lift_image (eqs : Equations T) (s) (x : A.obj.carrier s) :
    (lift i A h eqs).hom.onSort _ (image i A s x) = h.hom.onSort s x :=
  extend_gen i A h s x

end SHIGURE.Transport.Equational
