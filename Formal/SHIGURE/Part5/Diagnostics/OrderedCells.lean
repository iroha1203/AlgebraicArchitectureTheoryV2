import Formal.SHIGURE.Part5.Diagnostics.CellMap

/-!
# 構成16.2a　昇順の交差添字とその像

## Implementation notes

昇順添字の組を部分型で表す。頂点の像が等しくなる辺や面は退化とし、順序の保存が必要な性質には弱単調性を明示する。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Ordered

variable (I : Type u) [LinearOrder I] [Finite I]

/-- 構成16.2a の相異なる昇順二添字。 -/
abbrev Edge := {p : I × I // p.1 < p.2}

/-- 構成16.2a の相異なる昇順三添字。 -/
abbrev Face := {p : I × I × I // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

/-- 構成16.2a の交差に名前を付ける有限セル系。射影を添字の型、端点、三辺に簡約する。 -/
@[simps] def cells : Cells.{u} where
  V := I
  E := Edge I
  F := Face I
  s e := e.val.1
  t e := e.val.2
  e01 f := ⟨(f.val.1, f.val.2.1), f.property.1⟩
  e02 f := ⟨(f.val.1, f.val.2.2), f.property.1.trans f.property.2⟩
  e12 f := ⟨(f.val.2.1, f.val.2.2), f.property.2⟩
  v0 _ := rfl
  v1 _ := rfl
  v2 _ := rfl

variable {I} {J : Type u} [LinearOrder J] [Finite J]

/-- 構成16.2a の細分に伴うセル対応。三頂点が相異なる昇順の場合だけ面を残す。
頂点の像を入力写像に、辺と面の像を昇順を判定する条件式に簡約する。 -/
@[simps] def map (a : J → I) : CellMap (cells J) (cells I) where
  v := a
  e e := if h : a e.val.1 < a e.val.2 then some ⟨(a e.val.1, a e.val.2), h⟩ else none
  f f := if h : a f.val.1 < a f.val.2.1 ∧ a f.val.2.1 < a f.val.2.2 then
    some ⟨(a f.val.1, a f.val.2.1, a f.val.2.2), h⟩ else none

end SHIGURE.Diagnostic.Ordered
