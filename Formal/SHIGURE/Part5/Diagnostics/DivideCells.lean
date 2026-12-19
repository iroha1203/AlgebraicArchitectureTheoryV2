import Formal.SHIGURE.Part5.Diagnostics.DeformRename
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finite.Sum

/-!
# 定理16.22　辺分割と出現別の再三角形化

## Implementation notes

各出現を面と位置の対で区別する。分割後の辺 c, b には二つの none を使い、古い辺と各出現の辺は直和の別々の成分に置く。対応する古い辺を取り出す関数により、面内の重複を場合分けせず端点の一致を得る。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable (e : K.E)

/-- 定理16.22 の出現集合。面が同じでも位置を区別する。 -/
abbrev Occ (e : K.E) := {x : K.F × Fin 3 // side K x.1 x.2 = e}

/-- 定理16.22 の c,b 以外の辺。e 自体は取り除く。 -/
abbrev Link (e : K.E) := {a // a ≠ e} ⊕ Occ (K := K) e

/-- 定理16.22 の中心面の各位置の辺。 -/
def link (g : K.F) (i : Fin 3) : Link (K := K) e :=
  if h : side K g i = e then .inr ⟨(g,i),h⟩ else .inl ⟨side K g i,h⟩

/-- 定理16.22 の出現があれば新しい辺を取る。 -/
theorem link_of_eq (g : K.F) (i : Fin 3) (h : side K g i = e) :
    link e g i = .inr ⟨(g,i),h⟩ := dif_pos h

/-- 定理16.22 の他の辺は元の名前のまま保持する。 -/
theorem link_of_ne (g : K.F) (i : Fin 3) (h : side K g i ≠ e) :
    link e g i = .inl ⟨side K g i,h⟩ := dif_neg h

/-- 定理16.22 で保持辺と出現辺の旧名を読む。 -/
def original : Link (K := K) e → K.E
  | .inl a => a.val
  | .inr _ => e

/-- 定理16.22 の保持辺の旧名を読む。 -/
theorem original_kept (a : {x // x ≠ e}) :
    original (K := K) e (.inl a) = a.val := rfl

/-- 定理16.22 の全出現が同じ旧名を持つ。 -/
theorem original_occ (o : Occ (K := K) e) :
    original (K := K) e (.inr o) = e := rfl

/-- 定理16.22 の中心面での旧名はその位置の元の辺。 -/
theorem original_link (g : K.F) (i : Fin 3) :
    original (K := K) e (link e g i) = side K g i := by
  by_cases h : side K g i = e
  · rw [link_of_eq e g i h]
    exact h.symm
  · rw [link_of_ne e g i h]
    rfl

/-- 定理16.22 の辺分割。左の面が中心面、右が追加面。 -/
def cells (e : K.E) : Cells.{u} where
  V := Option K.V
  E := Option (Option (Link (K := K) e))
  F := K.F ⊕ Occ (K := K) e
  s
    | none => some (K.s e)
    | some none => none
    | some (some a) => some (K.s (original (K := K) e a))
  t
    | none => none
    | some none => some (K.t e)
    | some (some a) => some (K.t (original (K := K) e a))
  e01
    | .inl g => some (some (link e g 0))
    | .inr _ => none
  e02
    | .inl g => some (some (link e g 1))
    | .inr o => some (some (.inr o))
  e12
    | .inl g => some (some (link e g 2))
    | .inr _ => some none
  v0
    | .inr _ => rfl
    | .inl g => by
      dsimp only
      rw [original_link,original_link]
      exact congrArg some (K.v0 g)
  v1
    | .inr _ => rfl
    | .inl g => by
      dsimp only
      rw [original_link,original_link]
      exact congrArg some (K.v1 g)
  v2
    | .inr _ => rfl
    | .inl g => by
      dsimp only
      rw [original_link,original_link]
      exact congrArg some (K.v2 g)

/-- 定理16.22 の始点側の辺の端点。 -/
theorem c_ends :
    (cells (K := K) e).s none = some (K.s e) ∧ (cells (K := K) e).t none = none :=
  ⟨rfl,rfl⟩

/-- 定理16.22 の終点側の辺の端点。 -/
theorem b_ends :
    (cells (K := K) e).s (some none) = none ∧
      (cells (K := K) e).t (some none) = some (K.t e) :=
  ⟨rfl,rfl⟩

/-- 定理16.22 の保持辺と出現辺の端点は旧名の端点から読む。 -/
theorem link_ends (a : Link (K := K) e) :
    (cells (K := K) e).s (some (some a)) = some (K.s (original (K := K) e a)) ∧
    (cells (K := K) e).t (some (some a)) = some (K.t (original (K := K) e a)) :=
  ⟨rfl,rfl⟩

/-- 定理16.22 の中心面では元の位置を保つ。 -/
theorem center_side (g : K.F) (i : Fin 3) :
    side (cells (K := K) e) (.inl g) i = some (some (link e g i)) := by
  match i with
  | 0 | 1 | 2 => rfl

/-- 定理16.22 の追加面は順に c、出現辺、b を用いる。 -/
theorem extra_sides (o : Occ (K := K) e) :
    side (cells (K := K) e) (.inr o) 0 = none ∧
    side (cells (K := K) e) (.inr o) 1 = some (some (.inr o)) ∧
    side (cells (K := K) e) (.inr o) 2 = some none :=
  ⟨rfl,rfl,rfl⟩

end Division

end SHIGURE.Diagnostic.Deformation
