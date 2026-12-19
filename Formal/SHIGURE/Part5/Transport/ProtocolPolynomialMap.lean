import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialRecords
import Formal.SHIGURE.Part5.Transport.MarkedProtocolTwice

/-!
# 構成14.10b　各節での辺の忘却と係数変更

## Implementation notes

共通計算の比較を全て用い、線形性の制約だけを各頂点で検査する。
許容性の判定はこれらの関手と独立に行う。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier

variable (j : L ⥤q V) (f : Y ⟶ X) (η : P ⟶ pull f ⋙ Q)
    (d : Bounds V) (O : Paths V ⥤ Carrier X)

/-- 残る位置で線形な比較を取る。 -/
def keepPart (P : Carrier X ⥤ Type u) :
    Part d O P ⥤ Part (d.keep j) (paths j ⋙ O) P where
  obj x := ⟨x.val.keep j,x.typed.keep j⟩
  map a := ⟨(steps j O P).map a.val,fun i => a.src ((paths j).obj i),
    fun i => a.srcInv ((paths j).obj i),fun i => a.dst ((paths j).obj i),
    fun i => a.dstInv ((paths j).obj i)⟩
  map_id x := Part.Hom.ext ((steps j O P).map_id x.val)
  map_comp a b := Part.Hom.ext ((steps j O P).map_comp a.val b.val)

/-- 各節に制限を施す。 -/
def keep (P : Carrier X ⥤ Type u) :
    History d O P ⥤ History (d.keep j) (paths j ⋙ O) P :=
  Tree.map (keepPart j d O P)

/-- 線形な両端の比較を引き戻す。 -/
def changePart : Part d O P ⥤ Part d (O ⋙ pull f) Q where
  obj x := ⟨Change.send (pull f) η x.val,x.typed.change f η⟩
  map a := ⟨(Change.one (pull f) η O).map a.val,fun i => pull_linear f (a.src i),
    fun i => pull_linear f (a.srcInv i),fun i => pull_linear f (a.dst i),
    fun i => pull_linear f (a.dstInv i)⟩
  map_id x := Part.Hom.ext ((Change.one (pull f) η O).map_id x.val)
  map_comp a b := Part.Hom.ext ((Change.one (pull f) η O).map_comp a.val b.val)

/-- 全ての節で比較と印を係数変更する。 -/
def baseChange : History d O P ⥤ History d (O ⋙ pull f) Q :=
  Tree.map (changePart f η d O)

/-- 一段階の両端での比較の成分抽出。 -/
theorem keep_change_part :
    keepPart j d O P ⋙ changePart f η (d.keep j) (paths j ⋙ O) =
      changePart f η d O ⋙ keepPart j d (O ⋙ pull f) Q := rfl

/-- 生記録と全ての線形比較における交換式。 -/
theorem keep_change :
    keep j d O P ⋙ baseChange f η (d.keep j) (paths j ⋙ O) =
      baseChange f η d O ⋙ keep j d (O ⋙ pull f) Q :=
  (Tree.map_comp _ _).trans ((congrArg Tree.map (keep_change_part j f η d O)).trans
    (Tree.map_comp _ _).symm)

end SHIGURE.Transport.Execution.Marked.Poly
