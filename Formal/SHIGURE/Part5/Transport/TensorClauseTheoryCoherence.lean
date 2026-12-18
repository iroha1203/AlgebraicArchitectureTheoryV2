import Formal.SHIGURE.Part5.Transport.TensorClauseTheoryMaps

/-!
# 定理14.2　指定部分操作を含む解釈の交換同型の合成

## Implementation notes

外側の引き戻しを内側の交換に施すため、各対象で機能性が成り立つ
二つの図式の間の自然変換を引き戻す。各成分は `mapNat_step_app` で計算できる。
係数変更は一つに固定し、直接の交換同型と貼り合わせを関手圏の射として比較する。
-/

open CategoryTheory
universe u v w
noncomputable section
namespace SHIGURE.Transport.TensorClause.TheoryPath
open TensorDomainStructure

variable {k R : Type u} [CommRing k] [CommRing R] {S T U V : Signature.{u}}
  {C : Type v} [Category.{w} C]

variable [Algebra k R]

/-- 直接の交換同型の射は、変更先での逐次代入との関手の同定から得られる。 -/
theorem interchange_hom (p : TheoryPath k S T) (F : Source k R C T) (h : (p.checked F).Dom) :
    (p.interchange F h).hom = eqToHom (p.square F h).snd.symm := rfl

/-- 内側の交換により、外側の引き戻しは変更先で得られる図式にも定義される。 -/
theorem changed_dom (p : TheoryPath k S T) (q : TheoryPath k T U)
    (F : Source k R C U) (hq : (q.checked F).Dom)
    (hp : (p.checked ((q.checked F).get hq)).Dom) :
    ((p.change (algebraMap k R)).eval
      (((q.change (algebraMap k R)).eval (extend F)).get (q.square F hq).fst)).Dom :=
  (congrArg (fun G => ((p.change (algebraMap k R)).eval G).Dom) (q.square F hq).snd.symm).mp
    (p.square ((q.checked F).get hq) hp).fst

/-- 元の図式で二つの解釈を逐次評価してから拡大して得る関手を同定する。 -/
theorem comp_source (p : TheoryPath k S T) (q : TheoryPath k T U)
    (F : Source k R C U) (hq : (q.checked F).Dom)
    (hp : (p.checked ((q.checked F).get hq)).Dom) :
    extend (((p.comp q).checked F).get (p.checked_comp q F hq hp)) =
      extend ((p.checked ((q.checked F).get hq)).get hp) := by
  apply congrArg extend
  apply Part.get_eq_of_mem
  exact Part.mem_bind (g := p.checked) (Part.get_mem hq) (Part.get_mem hp)

/-- 拡大後に二つの解釈を逐次評価した関手を同定する。 -/
theorem comp_target (p : TheoryPath k S T) (q : TheoryPath k T U)
    (F : Source k R C U) (hq : (q.checked F).Dom)
    (hp : (p.checked ((q.checked F).get hq)).Dom) :
    (((p.comp q).change (algebraMap k R)).eval (extend F)).get
        ((p.comp q).square F (p.checked_comp q F hq hp)).fst =
      ((p.change (algebraMap k R)).eval
        (((q.change (algebraMap k R)).eval (extend F)).get (q.square F hq).fst)).get
          (p.changed_dom q F hq hp) := by
  apply Part.get_eq_of_mem
  exact Part.mem_bind (g := (p.change (algebraMap k R)).eval)
    (Part.get_mem (q.square F hq).fst) (Part.get_mem (p.changed_dom q F hq hp))

/-- 定理14.2 の解釈の二段階整合。内側の交換を外側で引き戻して貼り合わせる。 -/
theorem interchange_comp (p : TheoryPath k S T) (q : TheoryPath k T U)
    (F : Source k R C U) (hq : (q.checked F).Dom)
    (hp : (p.checked ((q.checked F).get hq)).Dom) :
    ((p.comp q).interchange F (p.checked_comp q F hq hp)).hom ≫
        eqToHom (p.comp_target q F hq hp) =
      eqToHom (p.comp_source q F hq hp) ≫
      (p.interchange ((q.checked F).get hq) hp).hom ≫
      (p.change (algebraMap k R)).mapNat (q.interchange F hq).hom
        (p.square ((q.checked F).get hq) hp).fst (p.changed_dom q F hq hp) := by
  simp only [interchange_hom, mapNat_transport, eqToHom_trans]

end SHIGURE.Transport.TensorClause.TheoryPath
