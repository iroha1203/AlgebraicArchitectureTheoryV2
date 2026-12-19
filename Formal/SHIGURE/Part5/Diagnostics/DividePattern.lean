import Formal.SHIGURE.Part5.Diagnostics.DivideSupport

/-!
# 定理16.22　辺分割の逆パターンと位置の一意性

## Implementation notes

三頂点は c と b から読む。出現添字の宇宙はセル名の宇宙から独立させ、有限性は辺への単射から得る。中心面の一致を許し、位置との対の単射性は辺の全出現条件から導く。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable {O : Type w}

/-- 定理16.22 の辺分割の逆パターン。元の系や再展開同型を含まない入力表。 -/
structure Pattern (W : Support L T) (O : Type w) where
  /-- 始点から分割点への辺。 -/
  c : L.E
  /-- 分割点から終点への辺。 -/
  b : L.E
  /-- 出現ごとの追加辺。 -/
  d : O → L.E
  /-- 出現ごとの追加面。 -/
  t : O → L.F
  /-- 対応する中心面。 -/
  center : O → L.F
  /-- 中心面における位置。 -/
  pos : O → Fin 3
  /-- 二辺の接続。 -/
  join : L.t c = L.s b
  /-- 分割点は始点と異なる。 -/
  vs : L.t c ≠ L.s c
  /-- 分割点は終点と異なる。 -/
  vt : L.t c ≠ L.t b
  /-- 二辺の相異。 -/
  cb : c ≠ b
  /-- 追加辺と c の相異。 -/
  dc : ∀ o, d o ≠ c
  /-- 追加辺と b の相異。 -/
  db : ∀ o, d o ≠ b
  /-- 追加辺の相異。 -/
  inj_d : Function.Injective d
  /-- 追加面の相異。 -/
  inj_t : Function.Injective t
  /-- 中心面は追加面に含まれない。 -/
  separate : ∀ o q, center o ≠ t q
  /-- 追加面の第一の辺。 -/
  first : ∀ o, L.e01 (t o) = c
  /-- 追加面の第二の辺。 -/
  middle : ∀ o, L.e02 (t o) = d o
  /-- 追加面の第三の辺。 -/
  last : ∀ o, L.e12 (t o) = b
  /-- 分割点の支持。 -/
  sv : W.v (L.t c) = W.v (L.s c)
  /-- 始点側の辺の支持。 -/
  sc : W.e c = W.v (L.s c)
  /-- 追加辺の支持。 -/
  sd : ∀ o, W.e (d o) = W.e b
  /-- 追加面の支持。 -/
  st : ∀ o, W.f (t o) = W.e b
  /-- 分割点に接する辺の全条件。 -/
  incident : ∀ a, L.s a = L.t c ∨ L.t a = L.t c ↔ a = c ∨ a = b
  /-- 始点側の辺の全出現。 -/
  at_c : ∀ g i, side L g i = c ↔ ∃ o, g = t o ∧ i = 0
  /-- 終点側の辺の全出現。 -/
  at_b : ∀ g i, side L g i = b ↔ ∃ o, g = t o ∧ i = 2
  /-- 追加辺の全出現。 -/
  at_d : ∀ g i o, side L g i = d o ↔
    (g = t o ∧ i = 1) ∨ (g = center o ∧ i = pos o)

namespace Pattern
variable (p : Pattern W O)

/-- 定理16.22 の出現添字の有限性は追加辺の相異から従う。 -/
theorem finite (p : Pattern W O) : Finite O := Finite.of_injective p.d p.inj_d

/-- 定理16.22 の逆パターンでの追加辺の向き。追加面の接続式を使う。 -/
theorem ends (o : O) : L.s (p.d o) = L.s p.c ∧ L.t (p.d o) = L.t p.b := by
  rw [← p.middle o,← p.first o,← p.last o]
  exact ⟨(L.v0 _).symm,L.v2 _⟩

/-- 定理16.22 の中心面の指定位置には対応する追加辺がある。 -/
theorem center_side (o : O) : side L (p.center o) (p.pos o) = p.d o :=
  (p.at_d _ _ _).mpr (.inr ⟨rfl,rfl⟩)

/-- 定理16.22 の異なる出現は同じ中心面でも位置の組が異なる。 -/
theorem center_injective : Function.Injective (fun o => (p.center o,p.pos o)) := by
  intro o q h
  apply p.inj_d
  rw [← p.center_side o,← p.center_side q]
  exact congrArg (fun x => side L x.1 x.2) h

end Pattern
end Division

end SHIGURE.Diagnostic.Deformation
