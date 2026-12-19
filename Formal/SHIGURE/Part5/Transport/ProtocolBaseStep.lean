import Formal.SHIGURE.Part5.Transport.ProtocolBaseState
import Formal.SHIGURE.Part5.Transport.MarkedProtocolKeep

/-!
# 構成14.10b　印と状態図式の係数変更

## Implementation notes

状態図式に関手を後合成し、印の輸送には点を読む関手の間の自然変換を使う。
係数変更で原始観測と比較が保たれる計算を各節で行う。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v'} [Category.{w'} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)

/-- 印の輸送は任意の状態写像と可換する。 -/
theorem point {X Y : C} (f : X ⟶ Y) (x : P.obj X) :
    Q.map (F.map f) (η.app X x) = η.app Y (P.map f x) :=
  (congrFun (η.naturality f) x).symm

/-- 一節の記録を係数変更する。 -/
def send (x : Step O P) : Step (O ⋙ F) Q :=
  ⟨(states F O).obj x.src,(states F O).obj x.dst,
    fun a => F.map (x.h a),fun a => η.app _ (x.mark a)⟩

/-- 各生成辺と観測の保存式を関手で送る。 -/
theorem valid_send {x : Step O P} (h : x.Valid) : (send F η x).Valid := by
  refine ⟨lawful F h.src,lawful F h.dst,?_,?_⟩
  · intro a b e
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (h.edge e)).trans (F.map_comp _ _))
  · intro a
    exact (F.map_comp _ _).symm.trans (congrArg F.map (h.observe a))

/-- 許容判定前の記録でも印の観測値の輸送式が成り立つ。 -/
theorem value_send (x : Step O P) (a : Paths V) :
    (send F η x).value a = η.app _ (x.value a) := by
  change Q.map (F.map (x.dst.obs a)) (Q.map (F.map (x.h a)) (η.app _ (x.mark a))) = _
  rw [point F η (x.h a)]
  exact point F η (x.dst.obs a) _

/-- 両端の比較射を状態図式の係数変更で送る。 -/
def one (O : Paths V ⥤ C) : Step O P ⥤ Step (O ⋙ F) Q where
  obj := send F η
  map f := {
    left := (states F O).mapIso f.left
    right := (states F O).mapIso f.right
    square a := (F.map_comp _ _).symm.trans ((congrArg F.map (f.square a)).trans (F.map_comp _ _))
    points a := (point F η _ _).trans (congrArg (η.app _) (f.points a)) }
  map_id _ := Step.Comparison.ext (Iso.ext ((states F O).map_id _))
    (Iso.ext ((states F O).map_id _))
  map_comp _ _ := Step.Comparison.ext (Iso.ext ((states F O).map_comp _ _))
    (Iso.ext ((states F O).map_comp _ _))

/-- 主要成分、全ての補助記録と比較の係数変更。 -/
def raw (O : Paths V ⥤ C) : Raw O P ⥤ Raw (O ⋙ F) Q := Tree.map (one F η O)

end SHIGURE.Transport.Execution.Marked.Change
