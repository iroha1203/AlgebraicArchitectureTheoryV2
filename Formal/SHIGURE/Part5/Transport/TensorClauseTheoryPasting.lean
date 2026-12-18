import Formal.SHIGURE.Part5.Transport.TensorClauseTheoryCoherence

/-!
# 定理14.2　三つの解釈の括弧付けと比較射の貼り合わせ

## Implementation notes

括弧付けが異なる二つの構文を比較するため、元の検査結果と変更後の評価結果の
それぞれに `Part.bind_assoc` を使う。三つの交換射は外側から順に適用する。
第三の交換には最初の二つの解釈の合成を作用させ、その成分を逐次計算できる形にする。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause.TheoryPath
open TensorDomainStructure

variable {k R : Type u} [CommRing k] [CommRing R] {S T U V : Signature.{u}}
  {C : Type v} [Category.{w} C]

/-- 第三の交換の引き戻しは、最初の二つの解釈を順に作用させることと一致する。 -/
theorem mapNat_comp (p : TheoryPath k S T) (q : TheoryPath k T U)
    {F G : C ⥤ Diagrams k U} (f : F ⟶ G)
    (hF : ((p.comp q).eval F).Dom) (hG : ((p.comp q).eval G).Dom) :
    (p.comp q).mapNat f hF hG = p.mapNat (q.mapNat f hF.fst hG.fst) hF.snd hG.snd := rfl

/-- 係数変更は解釈の括弧付けを保つ。 -/
theorem change_comp (p : TheoryPath k S T) (q : TheoryPath k T U) (b : k →+* R) :
    (p.comp q).change b = (p.change b).comp (q.change b) := rfl

/-- 同じ部分値の定義域に属することの証明を選び直しても評価は変わらない。 -/
private theorem same_get {α : Type*} {x y : Part α} (e : x = y) (hx : x.Dom) (hy : y.Dom) :
    x.get hx = y.get hy := by
  subst y
  rfl

variable [Algebra k R] (p : TheoryPath k S T) (q : TheoryPath k T U) (r : TheoryPath k U V)
  (F : Source k R C V)

/-- 元の図式での機能性・包含・核・交差の検査を括弧付けによらず実行できる。 -/
theorem checked_assoc :
    ((p.comp q).comp r).checked F = (p.comp (q.comp r)).checked F :=
  (Part.bind_assoc (r.checked F) q.checked p.checked).symm

/-- 合成順序の変更が拡大前の検査と得られる関手を保つ。 -/
theorem assoc_source (hl : (((p.comp q).comp r).checked F).Dom)
    (ht : ((p.comp (q.comp r)).checked F).Dom) :
    extend ((((p.comp q).comp r).checked F).get hl) =
      extend (((p.comp (q.comp r)).checked F).get ht) :=
  congrArg extend (same_get (p.checked_assoc q r F) hl ht)

/-- 変更先での評価は、変更された三つの式の逐次代入の結合則を満たす。 -/
theorem eval_changed_assoc :
    (((p.comp q).comp r).change (algebraMap k R)).eval (extend F) =
      ((p.comp (q.comp r)).change (algebraMap k R)).eval (extend F) := by
  simp only [change_comp, eval_assoc]

/-- 拡大後に独立に再評価した関手の括弧付けを変更する。 -/
theorem assoc_target (hl : (((p.comp q).comp r).checked F).Dom)
    (ht : ((p.comp (q.comp r)).checked F).Dom) :
    ((((p.comp q).comp r).change (algebraMap k R)).eval (extend F)).get
      (((p.comp q).comp r).square F hl).fst =
    (((p.comp (q.comp r)).change (algebraMap k R)).eval (extend F)).get
      ((p.comp (q.comp r)).square F ht).fst :=
  same_get (p.eval_changed_assoc q r F) (((p.comp q).comp r).square F hl).fst
    ((p.comp (q.comp r)).square F ht).fst

/-- 外側の比較射に内側の交換を貼り合わせる。二段の関手の同定を両端で使う。
外側の射を変数にしておくことで、既に貼り合わせた射にも適用できる。 -/
def paste (X : Source k R C U) (hq : (q.checked X).Dom)
    (hp : (p.checked ((q.checked X).get hq)).Dom)
    (f : extend ((p.checked ((q.checked X).get hq)).get hp) ⟶
      ((p.change (algebraMap k R)).eval (extend ((q.checked X).get hq))).get
        (p.square ((q.checked X).get hq) hp).fst) :
    extend (((p.comp q).checked X).get (p.checked_comp q X hq hp)) ⟶
      (((p.comp q).change (algebraMap k R)).eval (extend X)).get
        ((p.comp q).square X (p.checked_comp q X hq hp)).fst :=
  (eqToHom (p.comp_source q X hq hp) ≫ f ≫
      (p.change (algebraMap k R)).mapNat (q.interchange X hq).hom
        (p.square ((q.checked X).get hq) hp).fst (p.changed_dom q X hq hp)) ≫
    eqToHom (p.comp_target q X hq hp).symm

/-- 二段階整合を、両端を合成解釈にそろえた射について適用する。 -/
theorem paste_interchange (X : Source k R C U) (hq : (q.checked X).Dom)
    (hp : (p.checked ((q.checked X).get hq)).Dom) :
    p.paste q X hq hp (p.interchange ((q.checked X).get hq) hp).hom =
      ((p.comp q).interchange X (p.checked_comp q X hq hp)).hom := by
  rw [paste, ← p.interchange_comp q X hq hp, Category.assoc, eqToHom_trans]
  simp

/-- 直接交換を括弧付けの同定に沿って比較する。 -/
theorem interchange_assoc (hl : (((p.comp q).comp r).checked F).Dom)
    (ht : ((p.comp (q.comp r)).checked F).Dom) :
    eqToHom (p.assoc_source q r F hl ht) ≫ ((p.comp (q.comp r)).interchange F ht).hom ≫
        eqToHom (p.assoc_target q r F hl ht).symm =
      (((p.comp q).comp r).interchange F hl).hom := by
  simp only [interchange_hom, eqToHom_trans]

end SHIGURE.Transport.TensorClause.TheoryPath
