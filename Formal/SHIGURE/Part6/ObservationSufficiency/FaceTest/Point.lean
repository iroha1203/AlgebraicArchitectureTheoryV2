import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Safe

/-!
# 20.6 節の検査例　一つのループと一点への縮約

## Implementation notes

定義16.1 は同じ辺が三度現れる面を許す。一辺からなるループを一点へ縮約する
原始比較を固定し、面の型だけを動かす。読み取り値を一つにすると、空支持と
全支持をどちらも有限検査で扱える。
-/

namespace SHIGURE.LawSupport.FaceTest.Example

open Diagnostic

/-- 辺を持たない一点。 -/
def point : Cells where
  V := Unit
  E := Empty
  F := Empty
  s := Empty.elim
  t := Empty.elim
  e01 := Empty.elim
  e02 := Empty.elim
  e12 := Empty.elim
  v0 f := Empty.elim f
  v1 f := Empty.elim f
  v2 f := Empty.elim f

variable (F : Type) [Fintype F] [DecidableEq F]

/-- 一頂点のループ。どの面も三辺として同一のループを指定する。 -/
def loop : Cells where
  V := Unit
  E := Unit
  F := F
  s _ := ()
  t _ := ()
  e01 _ := ()
  e02 _ := ()
  e12 _ := ()
  v0 _ := rfl
  v1 _ := rfl
  v2 _ := rfl

/-- 各次元で唯一の値を読む支持。 -/
def all (K : Cells) : Support K Unit :=
  ⟨fun _ => Set.univ, fun _ => Set.univ, fun _ => Set.univ⟩

/-- 上位セルの唯一の読み取り値は下位セルにも属する。 -/
theorem all_mono (K : Cells) : (all K).FaceMono :=
  ⟨fun _ => Set.Subset.rfl, fun _ => Set.Subset.rfl, fun _ => Set.Subset.rfl,
    fun _ => Set.Subset.rfl, fun _ => Set.Subset.rfl⟩

/-- ループと各面を退化させる点への対応。 -/
def collapse : CellMap (loop F) point := ⟨fun _ => (), fun _ => none, fun _ => none⟩

/-- 20.6 節の検査に与える原始比較。 -/
def data : Primitive Unit Unit Unit (loop F) point where
  fine := id
  coarse := id
  fine_surj := Function.surjective_id
  coarse_surj := Function.surjective_id
  ρ := id
  factor := rfl
  left := all (loop F)
  right := all point
  left_mono := all_mono _
  right_mono := all_mono _
  cells := collapse F
  compatible := {
    edge := fun _ b => Empty.elim b
    collapse := fun _ _ => rfl
    face := fun _ b => Empty.elim b
    cancel := by intro f _; simp [collapse] }
  maps := {
    vertex := fun _ _ h => h
    edge := fun _ b => Empty.elim b
    face := fun _ b => Empty.elim b }

/-- 全支持に対する所属検査は各セルで常に真。 -/
def allTable {K : Cells} (b : Index K) : Table (all K) where
  toIndex := b
  hasV _ _ := isTrue trivial
  hasE _ _ := isTrue trivial
  hasF _ _ := isTrue trivial

/-- 一点のセル表。 -/
def pointTable : Table (all point) :=
  allTable {
    vertices := inferInstanceAs (Fintype Unit)
    edges := inferInstanceAs (Fintype Empty)
    faces := inferInstanceAs (Fintype Empty)
    vertexEq := inferInstanceAs (DecidableEq Unit)
    edgeEq := inferInstanceAs (DecidableEq Empty)
    faceEq := inferInstanceAs (DecidableEq Empty) }

/-- ループのセル表。 -/
def loopTable : Table (all (loop F)) :=
  allTable {
    vertices := inferInstanceAs (Fintype Unit)
    edges := inferInstanceAs (Fintype Unit)
    faces := inferInstanceAs (Fintype F)
    vertexEq := inferInstanceAs (DecidableEq Unit)
    edgeEq := inferInstanceAs (DecidableEq Unit)
    faceEq := inferInstanceAs (DecidableEq F) }

end SHIGURE.LawSupport.FaceTest.Example
