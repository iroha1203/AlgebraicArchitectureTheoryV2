import Formal.SHIGURE.Part5.Transport.ExactLawValues

/-!
# 構成14.4　Law の両辺と定数に共通な値対応

## Implementation notes

量を直接読む場合だけでなく、値 sort に着地する任意の項を読む。
部分項の定義可能性が失われないよう、第1章の値グラフを使う。
この読みは値の表示を通すので、係数も底で指定した担体で比較できる。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Native

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)}

/-- 値 sort の元の表示。両辺が別の項でも同じ写像を用いる。 -/
def readValue (X : Total K (native I)) (s : X.obj.lang.V.SortType)
    (v : X.obj.model.obj.carrier (X.obj.lang.embed.val.onSort s)) : Base.Point X.base :=
  Values.point X.frame.hom ⟨s,v⟩

/-- 定数と値を含む任意の項の出力を写すのは底の値写像である。 -/
theorem readValue_map (f : X ⟶ Y) (s : X.obj.lang.V.SortType)
    (v : X.obj.model.obj.carrier (X.obj.lang.embed.val.onSort s)) :
    readValue Y (f.map.lang.values.onSort s) ((Values.restrict f.map).onSort s v) =
      Base.point f.base (readValue X s v) := by
  have h : (Values.read I).map f.map ≫ Y.frame.hom =
      X.frame.hom ≫ (Values.prescribed K).map f.base := f.square
  exact (Values.point_comp ((Values.read I).map f.map) Y.frame.hom ⟨s,v⟩).symm.trans
    ((congrArg (fun g => Values.point g ⟨s,v⟩) h).trans (Values.point_comp _ _ _))

/-- Law の値グラフの保存と、そこで使う担体写像と指定値写像の一致。 -/
theorem term_map (f : X ⟶ Y) (s : X.obj.lang.V.SortType)
    {Γ : List X.obj.lang.P.signature.SortType}
    (t : Term X.obj.lang.P.signature Γ (X.obj.lang.embed.val.onSort s))
    (x : Assignment X.obj.model.obj.carrier Γ)
    (v : X.obj.model.obj.carrier (X.obj.lang.embed.val.onSort s))
    (h : t.Evaluates X.obj.model.obj x v) :
    (f.map.lang.names.formula t.graph).Holds Y.obj.model.obj
      (mapInputs f.map (Assignment.cons v x) rfl) ∧
    HEq ((Values.restrict f.map).onSort s v)
      (f.map.state.onSort (X.obj.lang.embed.val.onSort s) v) ∧
    readValue Y (f.map.lang.values.onSort s) ((Values.restrict f.map).onSort s v) =
      Base.point f.base (readValue X s v) :=
  ⟨formula_map f.map _ _ ((t.holds_graph_iff _ _ _).mpr ((t.mem_eval_iff _ _ _).mpr h)),
    Values.restrict_apply _ _ _,readValue_map f s v⟩

/-- 完全な輸送においては、項のグラフの成立から元の定義域と値も復元できる。 -/
theorem term_iff (e : X ≅ Y) {s : X.obj.lang.P.signature.SortType}
    {Γ : List X.obj.lang.P.signature.SortType} (t : Term X.obj.lang.P.signature Γ s)
    (x : Assignment X.obj.model.obj.carrier Γ) (v : X.obj.model.obj.carrier s) :
    (e.hom.map.lang.names.formula t.graph).Holds Y.obj.model.obj
      (mapInputs e.hom.map (Assignment.cons v x) rfl) ↔ t.Evaluates X.obj.model.obj x v :=
  (formula_iff ((Total.underlying K (native I)).mapIso e) t.graph (Assignment.cons v x)).trans
    ((t.holds_graph_iff _ _ _).trans (t.mem_eval_iff _ _ _))

end SHIGURE.Transport.Exact.Native
