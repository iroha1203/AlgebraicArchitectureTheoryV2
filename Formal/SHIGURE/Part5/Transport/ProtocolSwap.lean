import Formal.SHIGURE.Part5.Transport.ProtocolRestriction
import Mathlib.Combinatorics.Quiver.SingleObj
import Mathlib.Combinatorics.Quiver.Subquiver

/-!
# 例14.7(3)　交換の辺を忘れると増える構造保存射

## Implementation notes

一頂点一辺のグラフに `Quiver.SingleObj Unit` を用いる。辺を忘れた側は
その最小の `WideSubquiver` とし、頂点を保つ包含から両自由実行圏の間の
関手を作る。初めから離散圏を置くと、辺を選ぶ操作と制限関手の接続が見えない。
観測を単元集合に固定して、射の条件のうち交換との可換性だけを検査できるようにする。
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.Transport.Execution.Swap

/-- 例14.7(3) で頂点を残し、唯一のループを取り除いた部分グラフ。 -/
def noEdges : WideSubquiver (Quiver.SingleObj Unit) := ⊥

/-- 頂点をそのまま送り、選んだ辺を元のグラフの辺として読む包含。 -/
def inclusion : noEdges ⥤q Quiver.SingleObj Unit where
  obj v := v
  map e := e.val

/-- 制限後の自由実行圏に残る唯一の頂点。 -/
def vertex : Paths noEdges := (Paths.of noEdges).obj (Quiver.SingleObj.star Unit)

/-- 元の自由実行圏で交換を一度実行する長さ一の経路。 -/
def loop : (paths inclusion).obj vertex ⟶ (paths inclusion).obj vertex :=
  (Paths.of (Quiver.SingleObj Unit)).map (Quiver.SingleObj.toHom ())

/-- 例14.7(3) の二点を区別しない固定観測図式。 -/
def observation : Paths (Quiver.SingleObj Unit) ⥤ Type :=
  (Functor.const _).obj Unit

/-- 交換を生成辺に割り当て、全経路への作用を自由延長する。 -/
def states : Paths (Quiver.SingleObj Unit) ⥤ Type :=
  Paths.lift (V := Quiver.SingleObj Unit) (C := Type) {
    obj := fun _ => Bool
    map := fun _ => Bool.not }

/-- 第2章の固定観測上に置いた例14.7(3) の交換 protocol。 -/
def protocol : Protocol observation :=
  Over.mk (X := observation) (Y := states) {
    app := fun _ _ => ()
    naturality := by intros; rfl }

/-- 例14.7(3) の生成辺は実際に二点を交換する。 -/
theorem loop_apply (b : Bool) : protocol.left.map loop b = !b := rfl

/-- 例14.7(3) で交換の辺を忘れる関手。観測も同じ包含に沿って制限する。 -/
abbrev forgetEdge := restriction (paths inclusion) observation

/-- 例14.7(3) の肯定例。元の恒等射を制限すれば恒等射を得る。 -/
theorem forgetEdge_map_id :
    forgetEdge.map (𝟙 protocol) = 𝟙 (forgetEdge.obj protocol) :=
  forgetEdge.map_id protocol

/-- 例14.7(3) の定数写像。辺のないグラフの経路は空経路に限られ、
単元集合への観測も保つので、制限後の protocol の自己射になる。 -/
def constant (c : Bool) : forgetEdge.obj protocol ⟶ forgetEdge.obj protocol := by
  let f : (forgetEdge.obj protocol).left ⟶ (forgetEdge.obj protocol).left := {
    app := fun _ _ => c
    naturality := by
      intro a b p
      cases p with
      | nil => rfl
      | cons _ e => exact False.elim e.property }
  refine Over.homMk f ?_
  ext a x
  rfl

/-- 制限後の自己射の頂点成分は両方の入力を指定した定数に送る。 -/
theorem constant_apply (c b : Bool) : (constant c).left.app vertex b = c := rfl

/-- 例14.7(3) の非可換性。どちらの定数値でも元の生成辺に対する自然性が破れる。 -/
theorem constant_not_commute (c b : Bool) :
    (constant c).left.app vertex (protocol.left.map loop b) ≠
      protocol.left.map loop ((constant c).left.app vertex b) := by
  change c ≠ Bool.not c
  cases c <;> decide

/-- 例14.7(3) の反例。制限前の射ならば交換に対する自然性が必要なので、
定数写像は制限関手の自己射集合上の像に入らない。 -/
theorem constant_not_mem_range (c : Bool) :
    constant c ∉ Set.range (forgetEdge.map (X := protocol) (Y := protocol)) := by
  rintro ⟨f, h⟩
  apply constant_not_commute c false
  rw [← h]
  exact congrFun (f.left.naturality loop) false

/-- 例14.7(3) の帰結。交換の辺を忘れる制限関手は充満ではない。 -/
theorem forgetEdge_not_full : ¬ forgetEdge.Full := by
  intro h
  exact constant_not_mem_range false
    (h.map_surjective (X := protocol) (Y := protocol) (constant false))

end SHIGURE.Transport.Execution.Swap
