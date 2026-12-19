import Mathlib.Data.Set.Basic
import Mathlib.Data.Finite.Prod

/-!
# 定義16.1　三角形の出現とセル支持

## Implementation notes

辺と面は頂点列ではなく出現の型を持つ。面の三辺の同一性や端点の相異は課さない。有限性は全体の定義に含め、下位セルを取る関数を公開する。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic

/-- 頂点、辺、面の出現を区別する有限セル系。 -/
structure Cells where
  /-- 頂点の型。 -/
  V : Type u
  /-- 有向辺の型。 -/
  E : Type u
  /-- 三角形の出現の型。 -/
  F : Type u
  /-- 頂点の有限性。 -/
  [vertices : Finite V]
  /-- 辺の有限性。 -/
  [edges : Finite E]
  /-- 面の有限性。 -/
  [faces : Finite F]
  /-- 始点。 -/
  s : E → V
  /-- 終点。 -/
  t : E → V
  /-- 最初の辺。 -/
  e01 : F → E
  /-- 交代和で負号を取る辺。 -/
  e02 : F → E
  /-- 最後の辺。 -/
  e12 : F → E
  /-- 第零頂点の一致。 -/
  v0 : ∀ f, s (e01 f) = s (e02 f)
  /-- 第一頂点の一致。 -/
  v1 : ∀ f, t (e01 f) = s (e12 f)
  /-- 第二頂点の一致。 -/
  v2 : ∀ f, t (e02 f) = t (e12 f)

attribute [instance] Cells.vertices Cells.edges Cells.faces

/-- 各次元のセルで読める値の集合。 -/
structure Support (K : Cells.{u}) (T : Type v) where
  /-- 各頂点の支持。 -/
  v : K.V → Set T
  /-- 各辺の支持。 -/
  e : K.E → Set T
  /-- 各面の支持。 -/
  f : K.F → Set T

/-- 各セルの支持は直下の全てのセルで読める。 -/
structure Support.FaceMono {K : Cells.{u}} {T : Type v} (U : Support K T) : Prop where
  /-- 始点への包含。 -/
  src : ∀ x, U.e x ⊆ U.v (K.s x)
  /-- 終点への包含。 -/
  tgt : ∀ x, U.e x ⊆ U.v (K.t x)
  /-- 最初の辺への包含。 -/
  first : ∀ x, U.f x ⊆ U.e (K.e01 x)
  /-- 中央の辺への包含。 -/
  middle : ∀ x, U.f x ⊆ U.e (K.e02 x)
  /-- 最後の辺への包含。 -/
  last : ∀ x, U.f x ⊆ U.e (K.e12 x)

variable {K : Cells.{u}} {T : Type v}

/-- 頂点から交差で生成した支持。 -/
def Support.generated (K : Cells.{u}) (a : K.V → Set T) : Support K T where
  v := a
  e x := a (K.s x) ∩ a (K.t x)
  f x := (a (K.s (K.e01 x)) ∩ a (K.t (K.e01 x))) ∩
    (a (K.s (K.e02 x)) ∩ a (K.t (K.e02 x))) ∩ (a (K.s (K.e12 x)) ∩ a (K.t (K.e12 x)))

/-- 交差生成の支持は一般支持の条件を満たす。 -/
theorem Support.generated_mono (a : K.V → Set T) : (Support.generated K a).FaceMono :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2, fun _ _ h => h.1.1, fun _ _ h => h.1.2,
    fun _ _ h => h.2⟩

end SHIGURE.Diagnostic
