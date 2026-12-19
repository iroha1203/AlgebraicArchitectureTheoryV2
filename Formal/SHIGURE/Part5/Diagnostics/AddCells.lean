import Formal.SHIGURE.Part5.Diagnostics.Visible
import Mathlib.Data.Fintype.Option

/-!
# 定理16.22　三角形追加と支持

## Implementation notes

追加頂点と面に none、辺 c に none、辺 b に some none を使う。辺を端点対で表すとループや平行辺で新旧の同一視が起きるため、元の出現の名前を some で保つ。
-/

universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L M : Cells.{u}}
namespace Addition
variable (e : K.E) {T : Type v} (U : Support K T)

/-- 定理16.22 の三角形追加。辺 e の両端の一致も許す。 -/
def cells (e : K.E) : Cells.{u} where
  V := Option K.V
  E := Option (Option K.E)
  F := Option K.F
  s
    | none => some (K.s e)
    | some none => none
    | some (some a) => some (K.s a)
  t
    | none => none
    | some none => some (K.t e)
    | some (some a) => some (K.t a)
  e01
    | none => none
    | some g => some (some (K.e01 g))
  e02
    | none => some (some e)
    | some g => some (some (K.e02 g))
  e12
    | none => some none
    | some g => some (some (K.e12 g))
  v0
    | none => rfl
    | some g => congrArg some (K.v0 g)
  v1
    | none => rfl
    | some g => congrArg some (K.v1 g)
  v2
    | none => rfl
    | some g => congrArg some (K.v2 g)

/-- 定理16.22 の三角形追加で新しい三辺と端点を読む。 -/
theorem incidence :
    (cells (K := K) e).s none = some (K.s e) ∧ (cells (K := K) e).t none = none ∧
    (cells (K := K) e).s (some none) = none ∧
    (cells (K := K) e).t (some none) = some (K.t e) ∧
    (cells (K := K) e).e01 none = none ∧
    (cells (K := K) e).e02 none = some (some e) ∧
    (cells (K := K) e).e12 none = some none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- 定理16.22 の三角形追加では旧辺の両端が保たれる。 -/
theorem old_ends (a : K.E) :
    (cells (K := K) e).s (some (some a)) = some (K.s a) ∧
    (cells (K := K) e).t (some (some a)) = some (K.t a) := ⟨rfl,rfl⟩

/-- 定理16.22 の三角形追加では旧面の各位置の辺が保たれる。 -/
theorem old_sides (g : K.F) :
    (cells (K := K) e).e01 (some g) = some (some (K.e01 g)) ∧
    (cells (K := K) e).e02 (some g) = some (some (K.e02 g)) ∧
    (cells (K := K) e).e12 (some g) = some (some (K.e12 g)) := ⟨rfl,rfl,rfl⟩

/-- 定理16.22 の三角形追加の支持。新頂点と c には始点、b と面には e の支持を移す。 -/
def support : Support (cells (K := K) e) T where
  v
    | none => U.v (K.s e)
    | some x => U.v x
  e
    | none => U.v (K.s e)
    | some none => U.e e
    | some (some a) => U.e a
  f
    | none => U.e e
    | some g => U.f g

/-- 定理16.22 の三角形追加における四つの支持等式。 -/
theorem support_eq :
    (support e U).v none = U.v (K.s e) ∧ (support e U).e none = U.v (K.s e) ∧
      (support e U).e (some none) = U.e e ∧ (support e U).f none = U.e e :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- 定理16.22 の三角形追加では一般の face 単調支持が保たれる。 -/
theorem mono (hu : U.FaceMono) : (support e U).FaceMono where
  src
    | none => Set.Subset.rfl
    | some none => hu.src e
    | some (some a) => hu.src a
  tgt
    | none => Set.Subset.rfl
    | some none => hu.tgt e
    | some (some a) => hu.tgt a
  first
    | none => hu.src e
    | some g => hu.first g
  middle
    | none => Set.Subset.rfl
    | some g => hu.middle g
  last
    | none => Set.Subset.rfl
    | some g => hu.last g

end Addition

end SHIGURE.Diagnostic.Deformation
