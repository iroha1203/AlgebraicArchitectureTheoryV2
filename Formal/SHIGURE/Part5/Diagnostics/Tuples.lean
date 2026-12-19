import Formal.SHIGURE.Part5.Diagnostics.CellComplex
import Mathlib.Algebra.DirectSum.Module

/-!
# 補題16.26　Source ごとの全組の複体

## Implementation notes

Source ごとに定義16.1 のセル系を作る。異なる Source が同じ頂点集合を持っても別の成分である。全体には直和を使う。直積で置き換えると Source が無限の場合に有限台の条件が失われる。
-/

open CategoryTheory
open scoped DirectSum
universe u v w
noncomputable section
namespace SHIGURE.Diagnostic.SourceTuples
variable {S : Type u} (V : S → Type v) [∀ s, Finite (V s)]
  (Λ : Type w) [CommRing Λ]

/-- 補題16.26 の一つの Source のセル系。反復を含む全ての順序つき組を使う。 -/
def tuples (X : Type v) [Finite X] : Cells.{v} where
  V := X
  E := X × X
  F := X × X × X
  s := Prod.fst
  t := Prod.snd
  e01 t := (t.1,t.2.1)
  e02 t := (t.1,t.2.2)
  e12 t := t.2
  v0 _ := rfl
  v1 _ := rfl
  v2 _ := rfl

/-- 補題16.26 の頂点の直和。 -/
abbrev Vertices := ⨁ s, (V s → Λ)

/-- 補題16.26 の辺の直和。 -/
abbrev Edges := ⨁ s, (V s × V s → Λ)

/-- 補題16.26 の面の直和。 -/
abbrev Faces := ⨁ s, (V s × V s × V s → Λ)

/-- 補題16.26 の頂点差。 -/
def d₀ : Vertices V Λ →ₗ[Λ] Edges V Λ :=
  DirectSum.lmap fun s => (tuples (V s)).d0 Λ

/-- 補題16.26 の面での交代和。 -/
def d₁ : Edges V Λ →ₗ[Λ] Faces V Λ :=
  DirectSum.lmap fun s => (tuples (V s)).d1 Λ

/-- 補題16.26 の第一微分の座標式。 -/
theorem d₀_apply (a : Vertices V Λ) (s : S) (x y : V s) :
    d₀ V Λ a s (x,y) = a s y - a s x := by
  rw [d₀,DirectSum.lmap_apply]
  exact (tuples (V s)).d0_apply Λ _ _

/-- 補題16.26 の第二微分の座標式。 -/
theorem d₁_apply (z : Edges V Λ) (s : S) (x y t : V s) :
    d₁ V Λ z s (x,y,t) = z s (x,y) - z s (x,t) + z s (y,t) := by
  rw [d₁,DirectSum.lmap_apply]
  exact (tuples (V s)).d1_apply Λ _ _

/-- 補題16.26 の全組における二乗零。 -/
theorem square : (d₁ V Λ).comp (d₀ V Λ) = 0 := by
  apply LinearMap.ext
  intro a
  apply DirectSum.ext
  intro s
  funext t
  obtain ⟨x,y,t⟩ := t
  change d₁ V Λ (d₀ V Λ a) s (x,y,t) = 0
  rw [d₁_apply,d₀_apply,d₀_apply,d₀_apply,sub_sub_sub_cancel_right,sub_add_sub_cancel,sub_self]

/-- 補題16.26 の全組の短複体。 -/
def short : ShortComplex (ModuleCat.{max u v w} Λ) :=
  ShortComplex.mk (ModuleCat.ofHom (d₀ V Λ)) (ModuleCat.ofHom (d₁ V Λ))
    (ModuleCat.hom_ext (square V Λ))

/-- 補題16.26 の Source 名を保持する複体。 -/
def complex := Three.complex (short V Λ)

/-- 補題16.26 の複体の第一微分は Source ごとの頂点差。 -/
theorem complex_d_zero : (complex V Λ).d 0 1 = ModuleCat.ofHom (d₀ V Λ) :=
  Three.d_zero _

/-- 補題16.26 の複体の第二微分は Source ごとの面の交代和。 -/
theorem complex_d_one : (complex V Λ).d 1 2 = ModuleCat.ofHom (d₁ V Λ) :=
  Three.d_one _

end SHIGURE.Diagnostic.SourceTuples
