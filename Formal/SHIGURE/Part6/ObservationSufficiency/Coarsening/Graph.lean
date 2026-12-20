import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Table
import Formal.SHIGURE.Part5.Diagnostics.CellMap

/-!
# 構成20.8　原始表と商表のセル比較

## Implementation notes

定義16.1 の `Cells` に順序対で表した辺と空な面を与える。
商への写像は命題16.2 の `CellMap` であり、同じ商頂点で終わる辺を縮約するとき
その像を `none` とする。長さ零の辺を新設すると一次のコチェインが増えてしまう。
-/

namespace SHIGURE.Coarsening.Table

open Diagnostic
universe u

variable (M : Table.{u})

/-- 構成20.8 の単純有向辺。順序対の等号で平行な像を一つに数える。 -/
abbrev Edge := {p : M.V × M.V // M.edge p.1 p.2}

/-- 構成20.8 の面を持たないグラフを定義16.1 のセル系にする。 -/
def cells : Cells.{u} where
  V := M.V
  E := M.Edge
  F := PEmpty
  s e := e.val.1
  t e := e.val.2
  e01 := fun f => PEmpty.elim f
  e02 := fun f => PEmpty.elim f
  e12 := fun f => PEmpty.elim f
  v0 := fun f => PEmpty.elim f
  v1 := fun f => PEmpty.elim f
  v2 := fun f => PEmpty.elim f

/-- 構成20.8 の頂点支持から定義16.1 の交差で全支持を生成する。 -/
def supports : Support M.cells M.T := Support.generated M.cells M.support

/-- 構成20.8 の辺支持と定義16.1 の辺支持の一致。 -/
theorem supports_edge (e : M.Edge) :
    M.supports.e e = M.edgeSupport e.val.1 e.val.2 := rfl

/-- 可視部分系を作るための定義16.1 の包含条件。 -/
theorem supports_mono : M.supports.FaceMono := Support.generated_mono _

variable (R : M.Candidate)

/-- 構成20.8 の縮約と辺の向きを記録する原始セル対応。 -/
def projection : CellMap M.cells (M.quotient R).cells where
  v := R.2.proj
  e e :=
    if h : R.2.proj e.val.1 = R.2.proj e.val.2 then none
    else some ⟨(R.2.proj e.val.1, R.2.proj e.val.2), h, e.val.1, e.val.2,
      e.property, rfl, rfl⟩
  f := fun f => PEmpty.elim f

/-- `projection` の辺が縮約される必要十分条件。 -/
theorem projection_none (e : M.Edge) :
    (M.projection R).e e = none ↔ R.2.proj e.val.1 = R.2.proj e.val.2 := by
  dsimp only [projection]
  split <;> simp_all

/-- `projection` は両端を保ち、縮約時の端点差は零となる。面の条件は空。 -/
theorem projection_compatible : (M.projection R).Compatible where
  edge e b h := by
    dsimp only [projection] at h
    split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩
  collapse e h := (M.projection_none R e).mp h
  face := fun f => PEmpty.elim f
  cancel := fun f => PEmpty.elim f

/-- 命題16.2 の条件 3 を頂点支持の合併と辺支持の交差から導く。 -/
theorem projection_maps :
    (M.projection R).MapsSupport R.1.proj M.supports (M.quotient R).supports where
  vertex _ _ h := M.maps_support R h
  edge e b he t h := by
    obtain ⟨hs, ht⟩ := (M.projection_compatible R).edge e b he
    change (M.quotient R).support ((M.quotient R).cells.s b) _ ∧
      (M.quotient R).support ((M.quotient R).cells.t b) _
    rw [← hs, ← ht]
    exact M.maps_edgeSupport R (v := e.val.1) (w := e.val.2) h
  face := fun f => PEmpty.elim f

end SHIGURE.Coarsening.Table
