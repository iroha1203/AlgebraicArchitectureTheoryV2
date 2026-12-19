import Formal.SHIGURE.Part5.Diagnostics.DeformRename
import Formal.SHIGURE.Part5.Diagnostics.AddCells

/-!
# 定理16.22　三角形追加の逆パターン

## Implementation notes

端点は指定された辺から読む。三辺の出現条件を単なる必要条件に弱めず、全ての面と位置に対する同値として保持する。削除後の系も付け替え同型も入力には含めない。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Addition

/-- 定理16.22 の三角形追加の逆パターン。v, w は e の始点と終点、v' は c の終点。 -/
structure Pattern (W : Support L T) where
  /-- 保持する辺。 -/
  e : L.E
  /-- 始点から新頂点への辺。 -/
  c : L.E
  /-- 新頂点から終点への辺。 -/
  b : L.E
  /-- 削除する面。 -/
  f : L.F
  /-- 保持辺と第一辺の相異。 -/
  ec : e ≠ c
  /-- 保持辺と第三辺の相異。 -/
  eb : e ≠ b
  /-- 第一辺と第三辺の相異。 -/
  cb : c ≠ b
  /-- 新頂点と始点の相異。 -/
  vs : L.t c ≠ L.s e
  /-- 新頂点と終点の相異。 -/
  vt : L.t c ≠ L.t e
  /-- 面の第一の辺。 -/
  first : L.e01 f = c
  /-- 面の第二の辺。 -/
  middle : L.e02 f = e
  /-- 面の第三の辺。 -/
  last : L.e12 f = b
  /-- 新頂点の支持。 -/
  sv : W.v (L.t c) = W.v (L.s e)
  /-- 第一辺の支持。 -/
  sc : W.e c = W.v (L.s e)
  /-- 第三辺の支持。 -/
  sb : W.e b = W.e e
  /-- 面の支持。 -/
  sf : W.f f = W.e e
  /-- 新頂点の全接続。 -/
  incident : ∀ a, L.s a = L.t c ∨ L.t a = L.t c ↔ a = c ∨ a = b
  /-- 第一辺の全出現。 -/
  at_c : ∀ g i, side L g i = c ↔ g = f ∧ i = 0
  /-- 第三辺の全出現。 -/
  at_b : ∀ g i, side L g i = b ↔ g = f ∧ i = 2

/-- 定理16.22 の逆パターンの向きは三辺の順と定義16.1 の接続式から従う。 -/
theorem Pattern.ends (p : Pattern W) :
    L.s p.c = L.s p.e ∧ L.t p.c = L.s p.b ∧ L.t p.e = L.t p.b := by
  rw [← p.first,← p.middle,← p.last]
  exact ⟨L.v0 _,L.v1 _,L.v2 _⟩

/-- 定理16.22 の三角形追加は常に逆パターンの全接続条件を実現する。 -/
def pattern (e : K.E) (U : Support K T) : Pattern (support e U) where
  e := some (some e)
  c := none
  b := some none
  f := none
  ec := by intro h; cases h
  eb := by intro h; cases h
  cb := by intro h; cases h
  vs := by intro h; cases h
  vt := by intro h; cases h
  first := rfl
  middle := rfl
  last := rfl
  sv := rfl
  sc := rfl
  sb := rfl
  sf := rfl
  incident a := by
    change Option (Option K.E) at a
    rcases a with _ | (_ | a) <;> simp [incidence,old_ends]
    intro h
    cases h
  at_c g i := by
    change Option K.F at g
    match i with
    | 0 =>
      change (cells (K := K) e).e01 g = none ↔ _
      cases g <;> simp [incidence,old_sides]
    | 1 =>
      change (cells (K := K) e).e02 g = none ↔ _
      cases g <;> simp [incidence,old_sides]
    | 2 =>
      change (cells (K := K) e).e12 g = none ↔ _
      cases g <;> simp [incidence,old_sides]
  at_b g i := by
    change Option K.F at g
    match i with
    | 0 =>
      change (cells (K := K) e).e01 g = some none ↔ _
      cases g <;> simp [incidence,old_sides]
      intro h
      cases h
    | 1 =>
      change (cells (K := K) e).e02 g = some none ↔ _
      cases g <;> simp [incidence,old_sides] <;> intro h <;> cases h
    | 2 =>
      change (cells (K := K) e).e12 g = some none ↔ _
      cases g <;> simp [incidence,old_sides]
      intro h
      cases h

end Addition

end SHIGURE.Diagnostic.Deformation
