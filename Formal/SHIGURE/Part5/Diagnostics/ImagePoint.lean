import Formal.SHIGURE.Part5.Diagnostics.ImageIndices
import Formal.SHIGURE.Part5.Diagnostics.TriangleCohomology
import Formal.SHIGURE.Part5.Diagnostics.CellComparison

/-!
# 構成16.5　一点への三角形の比較

## Implementation notes

例16.7 では構成16.2a の面なし三角形と同じ評価と reading を一点で使い、全辺を退化させる。恒等比較では三辺とも写る。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point
open Triangle

/-- 例16.7 の粗側の一点。 -/
def cells : Cells where
  V := Unit
  E := Empty
  F := Empty
  s := Empty.elim
  t := Empty.elim
  e01 := Empty.elim
  e02 := Empty.elim
  e12 := Empty.elim
  v0 f := f.elim
  v1 f := f.elim
  v2 f := f.elim

/-- 例16.7 の全辺が退化する比較。 -/
def collapse : CellMap Triangle.cells cells :=
  ⟨fun _ => (), fun _ => none, fun _ => none⟩

/-- 例16.7 の比較は命題16.2 の辺と面の条件を満たす。 -/
theorem compatible : collapse.Compatible where
  edge _ b _ := b.elim
  collapse _ _ := rfl
  face f := f.elim
  cancel f := f.elim

/-- 例16.7 の粗側も構成16.2a の実現ラベルを共有する。 -/
def coarse : Input data cells PUnit.{1} where
  q := id
  surj := Function.surjective_id
  sufficient _ _ _ h := congrArg _ h
  support := Support.generated cells (fun _ => Set.univ)
  mono := Support.generated_mono _

/-- 例16.7 の比較は唯一の値を保つので支持が整合する。 -/
theorem supports : collapse.MapsSupport id input.support coarse.support where
  vertex _ _ _ := Set.mem_univ _
  edge _ b _ := b.elim
  face f := f.elim

/-- 例16.7 の命題16.2 による有理比較。 -/
def comparison := input.comparison coarse ℚ collapse id rfl compatible supports

/-- 例16.7 の比較ではどの辺も退化する。同じ三角形の恒等比較では退化しない。 -/
theorem vertical (a : Triangle.cells.E) :
    a ∈ {e | collapse.e e = none} ∧ (CellMap.identity Triangle.cells).e a ≠ none :=
  ⟨rfl, by simp⟩

/-- 例16.7 の粗頂点上には三頂点が全て残る。 -/
def vertices : OverVertex collapse () ≃ Fin 3 where
  toFun v := v.val
  invFun i := ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 例16.7 の退化辺は三辺全てである。 -/
def edges : VerticalEdge collapse ≃ Fin 3 where
  toFun v := v.val
  invFun i := ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Point

end SHIGURE.Diagnostic.Image
