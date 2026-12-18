import Formal.SHIGURE.Part5.Transport.ModeTransport
import Formal.SHIGURE.Part5.Transport.ExactTerms

/-!
# 定理14.5　実現のテストで取り出した観測の可換性

## Implementation notes

実現そのものは許可理論上に保ち、指定されたテストでの観測を第1章の構造と
評価事実の圏に取り出す。観測値は固定した出力の表示に移した後で比較する。
-/

open CategoryTheory
universe u v w j h
noncomputable section
namespace SHIGURE.Transport.Exact.Evaluation

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {C : Type v} [Category.{w} C] {r : J ⥤ Base K} {p : C ⥤ J}
  (D : Evaluation r p)

/-- このテストでの指定事実と原始評価を同時に読み出す。 -/
def observe : Reading r p D.display ⥤ Total K (native I) where
  obj X := {
    base := X.data.base
    obj := D.functor.obj X.data.obj
    frame := X.data.frame
    same := X.data.same
    fixed := X.data.fixed
    scalar := X.data.scalar
    atom := X.data.atom
    labelled := X.data.labelled }
  map f := {
    base := f.arrow.base
    map := D.functor.map f.arrow.map
    square := f.arrow.square
    facts := f.arrow.facts }
  map_id _ := Total.Hom.ext rfl (D.functor.map_id _)
  map_comp _ _ := Total.Hom.ext rfl (D.functor.map_comp _ _)

/-- 全ての射で量を読み取った結果が指定値写像と可換である。 -/
theorem observe_map {X Y : Reading r p D.display} (f : X ⟶ Y)
    (q : (D.functor.obj X.data.obj).lang.P.signature.Quantity)
    (x : Assignment (D.read X.data.obj).obj.carrier
        ((D.functor.obj X.data.obj).lang.P.signature.quantityArity q).inputs) :
    Native.observe (D.observe.obj Y) ((r.map (p.map f.arrow.map)).lang.names.onQuantity q)
      (Native.mapInputs (D.functor.map f.arrow.map) x
        (congrArg Arity.inputs ((r.map (p.map f.arrow.map)).lang.names.quantityArity q))) =
    Base.point f.arrow.base (Native.observe (D.observe.obj X) q x) :=
  Native.observe_map (D.observe.map f) q x

/-- どの原始評価事実も、指定した位置で入力と値ごと送られる。 -/
theorem observation_fact {X Y : Reading r p D.display} (f : X ⟶ Y)
    (k : X.data.base.lang.Index) :
    Native.mapFact (D.functor.map f.arrow.map) (X.data.atom k) =
      Y.data.atom (f.arrow.base.lang.index k) :=
  f.arrow.facts k

end SHIGURE.Transport.Exact.Evaluation
