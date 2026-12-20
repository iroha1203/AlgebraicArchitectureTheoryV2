import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Cycle
import Formal.SHIGURE.Part5.Diagnostics.Cells

/-!
# 定理20.14　閉路側と道側のセル系

## Implementation notes

頂点と辺には巡回群の添字と二種類を表す真理値を使う。閉路と道の差を
辺の型の条件に置くことで、道側では a₀ が支持の選び方によらず存在しない。
両側の頂点とその支持、粗セル系は共通にする。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
variable {k : ℕ}

/-- 定理20.14 の一頂点の粗セル系。 -/
def point : Cells.{0} where
  V := Unit
  E := Empty
  F := Empty
  s := Empty.elim
  t := Empty.elim
  e01 := Empty.elim
  e02 := Empty.elim
  e12 := Empty.elim
  v0 := fun f => nomatch f
  v1 := fun f => nomatch f
  v2 := fun f => nomatch f

/-- 定理20.14 の第一種の細頂点。 -/
def v (i : C k) : C k × Bool := (i, false)

/-- 定理20.14 の第二種の細頂点。 -/
def w (i : C k) : C k × Bool := (i, true)

/-- 定理20.14 の二種の細辺。閉路では全て、道では a₀ 以外の全てを取る。 -/
abbrev Edge (k : ℕ) (closed : Bool) :=
  {e : C k × Bool // e.2 = true ∨ closed = true ∨ e.1 ≠ 0}

/-- 定理20.14 の閉路または道。辺の二種類はいずれも始点の名で指定できる。 -/
def cells (k : ℕ) (closed : Bool) : Cells.{0} where
  V := C k × Bool
  E := Edge k closed
  F := Empty
  s e := e.val
  t e := if e.val.2 then v (e.val.1 + 1) else w e.val.1
  e01 := Empty.elim
  e02 := Empty.elim
  e12 := Empty.elim
  v0 := fun f => nomatch f
  v1 := fun f => nomatch f
  v2 := fun f => nomatch f

/-- 定理20.14 の a_i は v_i から w_i に向かう。 -/
def a {closed : Bool} (i : C k) (h : closed = true ∨ i ≠ 0) : (cells k closed).E :=
  ⟨(i, false), Or.inr h⟩

/-- 定理20.14 の b_i は w_i から v_{i+1} に向かう。 -/
def b (closed : Bool) (i : C k) : (cells k closed).E :=
  ⟨(i, true), Or.inl rfl⟩

/-- 閉路と道の双方で細辺の全てを二種の表示で尽くす。 -/
theorem edge_cases {closed : Bool} (e : (cells k closed).E) :
    (∃ i h, e = a i h) ∨ ∃ i, e = b closed i := by
  obtain ⟨⟨i, t⟩, h⟩ := e
  cases t
  · exact Or.inl ⟨i, h.resolve_left (by decide : false ≠ true), rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- 道側で a₀ が欠け、閉路側では存在する。 -/
theorem edge_zero (closed : Bool) :
    (∃ e : (cells k closed).E, e.val = (0, false)) ↔ closed = true := by
  constructor
  · rintro ⟨e, he⟩
    have h := e.property
    rw [he] at h
    exact (h.resolve_left (by decide : false ≠ true)).resolve_right (fun hn => hn rfl)
  · exact fun h => ⟨a 0 (Or.inl h), rfl⟩

/-- 定理20.14 の細頂点支持。二つの reading の値が並ぶ頂点は第二種だけ。 -/
def tags (x : C k × Bool) : Set (Source k) :=
  {s | s.1 = x.1 ∨ x.2 = true ∧ s.1 = x.1 + 1}

/-- 粗頂点は全支持を持つ。 -/
def coarseSupport (k : ℕ) : Support point (C k) := Support.generated point fun _ => Set.univ

/-- 定理20.14 の細辺支持は、共通の頂点支持から定義16.1 の交差で生成する。 -/
def fineSupport (k : ℕ) (closed : Bool) : Support (cells k closed) (Source k) :=
  Support.generated _ tags

end SHIGURE.LawSupport.Cycle
