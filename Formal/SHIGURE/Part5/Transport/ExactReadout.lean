import Formal.SHIGURE.Part5.Transport.ExactComponents
import Formal.SHIGURE.Part5.Transport.ExactTransport

/-!
# 構成14.4　値表示での可換性と固定係数

## Implementation notes

実現内部の値 sort の元を底の指定値へ読み出してから比較する。異なる名前の
値 sort が同じ型を持つこともあるので、常に sort と値の対を運ぶ。
観測については量の宣言に対応する原始操作の入力写像を使う。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact
variable {I : Type u} {K : I → Type u}

namespace Values

/-- 値の部分構造における型付きの元。 -/
abbrev Point (V : Values I) := Σ s, V.data.carrier s

/-- 表示間の射を各元に適用する。 -/
def point {A B : Values I} (f : A ⟶ B) (x : Point A) : Point B :=
  ⟨f.lang.values.onSort x.1,f.w.onSort x.1 x.2⟩

/-- 値表示の合成を元で評価する。 -/
theorem point_comp {A B C : Values I} (f : A ⟶ B) (g : B ⟶ C) (x : Point A) :
    point (f ≫ g) x = point g (point f x) :=
  Sigma.ext rfl (heq_of_eq (overComp_apply f.lang.values g.lang.values f.w g.w x.1 x.2))

/-- 表示の同型は任意の指定値を重複なく表す。 -/
def pointEquiv {A B : Values I} (e : A ≅ B) : Point A ≃ Point B where
  toFun := point e.hom
  invFun := point e.inv
  left_inv x := by
    rw [← point_comp, e.hom_inv_id]
    exact Sigma.ext rfl (heq_of_eq (overId_apply (StructureMap.id _) x.1 x.2))
  right_inv x := by
    rw [← point_comp, e.inv_hom_id]
    exact Sigma.ext rfl (heq_of_eq (overId_apply (StructureMap.id _) x.1 x.2))

end Values

namespace Native

/-- 量の出力を値の部分構造で読む。 -/
def quantityPoint (X : Native I) (q : X.lang.P.signature.Quantity)
    (x : Assignment X.model.obj.carrier (X.lang.P.signature.quantityArity q).inputs) :
    Values.Point ((Values.read I).obj X) :=
  ⟨X.lang.output q, cast (congrArg X.model.obj.carrier (X.lang.typed q).symm)
    (X.model.obj.quantity q x)⟩

/-- 原始量の実現の間の可換性。宣言の arity によって各入力を運ぶ。 -/
theorem quantityPoint_map {X Y : Native I} (f : X ⟶ Y) (q : X.lang.P.signature.Quantity)
    (x : Assignment X.model.obj.carrier (X.lang.P.signature.quantityArity q).inputs) :
    Values.point ((Values.read I).map f) (quantityPoint X q x) =
      quantityPoint Y (f.lang.names.onQuantity q)
        (mapInputs f x (congrArg Arity.inputs (f.lang.names.quantityArity q))) := by
  refine Sigma.ext (f.lang.output q) ?_
  refine (Values.restrict_apply f _ _).trans ?_
  refine (Values.apply_congr f (X.lang.typed q) (cast_heq _ (X.model.obj.quantity q x))).trans ?_
  refine (heq_of_eq (f.state.quantity_comm q x)).trans ?_
  rw [SignatureNames.restrict_quantity_apply]
  unfold quantityPoint
  exact (cast_heq _ _).trans (cast_heq _ _).symm

variable {X Y : Total K (native I)}

/-- 観測または量を、底で指定された値対象において評価する。 -/
def observe (X : Total K (native I)) (q : X.obj.lang.P.signature.Quantity)
    (x : Assignment X.obj.model.obj.carrier (X.obj.lang.P.signature.quantityArity q).inputs) :
    Base.Point X.base :=
  Values.point X.frame.hom (quantityPoint X.obj q x)

/-- 全体圏のどの射も観測と同じ値写像を使う。 -/
theorem observe_map (f : X ⟶ Y) (q : X.obj.lang.P.signature.Quantity)
    (x : Assignment X.obj.model.obj.carrier (X.obj.lang.P.signature.quantityArity q).inputs) :
    observe Y (f.map.lang.names.onQuantity q)
      (mapInputs f.map x (congrArg Arity.inputs (f.map.lang.names.quantityArity q))) =
      Base.point f.base (observe X q x) := by
  unfold observe
  rw [← quantityPoint_map, ← Values.point_comp]
  have h : (Values.read I).map f.map ≫ Y.frame.hom =
      X.frame.hom ≫ (Values.prescribed K).map f.base := f.square
  rw [h, Values.point_comp]
  rfl

/-- 実現の固定係数 sort の担体は指定した K である。 -/
theorem scalar_carrier (X : Total K (native I)) (j : I) :
    X.obj.model.obj.carrier (X.obj.lang.embed.val.onSort (X.obj.lang.coeff j)) = K j :=
  X.scalar_eq j

/-- 実現の担体写像そのものが固定係数上で恒等となる。 -/
theorem scalar_map (f : X ⟶ Y) (j : I)
    (x : X.obj.model.obj.carrier (X.obj.lang.embed.val.onSort (X.obj.lang.coeff j))) :
    HEq (f.map.state.onSort (X.obj.lang.embed.val.onSort (X.obj.lang.coeff j)) x) x :=
  ((Values.fixes_read f.map).mp (Total.map_fixes f) j).2 x

end Native
end SHIGURE.Transport.Exact
