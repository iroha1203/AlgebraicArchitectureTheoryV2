import Formal.SHIGURE.Part5.Transport.TensorClauseTheoryPasting

/-!
# 定理14.2　指定部分操作を含む三つの解釈の合成

## Implementation notes

元の図式で各段の条件を与えると、両方の括弧付けで検査が通る。
外側の交換に内側の交換を順に貼り合わせた射を明示し、
二つの直接交換とそれぞれ比較する。変更先では機能性の再検査を要求しない。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause.TheoryPath

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {S T U V : Signature.{u}} {C : Type v} [Category.{w} C]
  (p : TheoryPath k S T) (q : TheoryPath k T U) (r : TheoryPath k U V)
  (F : Source k R C V)
  (hr : (r.checked F).Dom)
  (hq : (q.checked ((r.checked F).get hr)).Dom)
  (hp : (p.checked ((q.checked ((r.checked F).get hr)).get hq)).Dom)

include hr hq hp

/-- 各段の検査から左の括弧付けの定義可能性を取り出す。 -/
theorem checked_left : (((p.comp q).comp r).checked F).Dom :=
  (p.comp q).checked_comp r F hr (p.checked_comp q ((r.checked F).get hr) hq hp)

/-- 同じ条件から右の括弧付けの定義可能性も得られる。 -/
theorem checked_right : ((p.comp (q.comp r)).checked F).Dom :=
  (congrArg Part.Dom (p.checked_assoc q r F)).mp (p.checked_left q r F hr hq hp)

/-- 一つ目の交換に、二つ目と三つ目の交換を引き戻して貼り合わせた自然変換。 -/
def pasteTwice :=
  (p.comp q).paste r F hr (p.checked_comp q ((r.checked F).get hr) hq hp)
    (p.paste q ((r.checked F).get hr) hq hp
      (p.interchange ((q.checked ((r.checked F).get hr)).get hq) hp).hom)

/-- 二段の整合を二度適用することで、左の括弧付けでの直接交換を得る。 -/
theorem pasteTwice_eq :
    p.pasteTwice q r F hr hq hp =
      (((p.comp q).comp r).interchange F
        ((p.comp q).checked_comp r F hr (p.checked_comp q ((r.checked F).get hr) hq hp))).hom :=
  (congrArg ((p.comp q).paste r F hr (p.checked_comp q ((r.checked F).get hr) hq hp))
    (p.paste_interchange q ((r.checked F).get hr) hq hp)).trans
      ((p.comp q).paste_interchange r F hr (p.checked_comp q ((r.checked F).get hr) hq hp))

/-- 定理14.2 の三段階整合。左の括弧付けの `pasteTwice_eq` に続き、
右の括弧付けの直接交換も同じ三つの交換射の貼り合わせに一致する。 -/
theorem interchange_triple :
    eqToHom (p.assoc_source q r F
      ((p.comp q).checked_comp r F hr (p.checked_comp q ((r.checked F).get hr) hq hp))
      (p.checked_right q r F hr hq hp)) ≫
    ((p.comp (q.comp r)).interchange F (p.checked_right q r F hr hq hp)).hom ≫
      eqToHom (p.assoc_target q r F
        ((p.comp q).checked_comp r F hr (p.checked_comp q ((r.checked F).get hr) hq hp))
        (p.checked_right q r F hr hq hp)).symm = p.pasteTwice q r F hr hq hp :=
  (p.interchange_assoc q r F
    ((p.comp q).checked_comp r F hr (p.checked_comp q ((r.checked F).get hr) hq hp))
    (p.checked_right q r F hr hq hp)).trans (p.pasteTwice_eq q r F hr hq hp).symm

end SHIGURE.Transport.TensorClause.TheoryPath
