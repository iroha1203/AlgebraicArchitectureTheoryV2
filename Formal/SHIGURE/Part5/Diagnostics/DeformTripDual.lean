import Formal.SHIGURE.Part5.Diagnostics.DeformBoth
import Formal.SHIGURE.Part5.Diagnostics.DeformDual

/-!
# 定理16.22　有限合成での往復の双対化

## Implementation notes

逆向きの基本変形を含む列では、両端で往復と恒等の差を計算する。
一方の往復が恒等であることを使う `Strong.pull_rs` は一般の列には適用できない。
そこで `Both.left` と `Both.right` に共通の `RoundTrip` の式を任意のコチェインで評価し、
定義16.1 の双対微分によるホモトピーの式を得る。合成順の反転には `Cells.pull_comp` を使う。
-/

open Finsupp

universe u r

namespace SHIGURE.Diagnostic.Deformation

variable {K L : Cells.{u}} {Λ : Type r} [CommRing Λ]
  {a : Chain K L Λ} {b : Chain L K Λ} (d : RoundTrip a b)

/-- 定理16.22 の任意可換環上で式(16.22a)を合成した `RoundTrip.hom₀` から、
双対ホモトピーの零次の式を導く API。 -/
theorem RoundTrip.pull_hom₀ :
    LinearMap.id - (Cells.pull a.v).comp (Cells.pull b.v) =
      (Cells.pull d.h₀).comp (K.d0 Λ) := by
  rw [← Cells.pull_comp, Cells.d0, ← Cells.pull_comp]
  apply LinearMap.ext
  intro z
  funext v
  have h := congrArg (llift Λ Λ Λ K.V z) (d.hom₀ (single v 1))
  rw [map_sub] at h
  simpa [Cells.pull_apply] using h

/-- 定理16.22 の任意可換環上で式(16.22a)を合成した `RoundTrip.hom₁` から、
双対ホモトピーの一次で両方の微分が現れる式を導く API。 -/
theorem RoundTrip.pull_hom₁ :
    LinearMap.id - (Cells.pull a.e).comp (Cells.pull b.e) =
      (Cells.pull d.h₁).comp (K.d1 Λ) + (K.d0 Λ).comp (Cells.pull d.h₀) := by
  rw [← Cells.pull_comp, Cells.d1, Cells.d0, ← Cells.pull_comp, ← Cells.pull_comp]
  apply LinearMap.ext
  intro z
  funext e
  have h := congrArg (llift Λ Λ Λ K.E z) (d.hom₁ (single e 1))
  rw [map_sub, map_add] at h
  simpa [Cells.pull_apply] using h

/-- 定理16.22 の任意可換環上で式(16.22a)を合成した `RoundTrip.hom₂` から、
双対ホモトピーの二次の式を導く API。 -/
theorem RoundTrip.pull_hom₂ :
    LinearMap.id - (Cells.pull a.f).comp (Cells.pull b.f) =
      (K.d1 Λ).comp (Cells.pull d.h₁) := by
  rw [← Cells.pull_comp, Cells.d1, ← Cells.pull_comp]
  apply LinearMap.ext
  intro z
  funext f
  have h := congrArg (llift Λ Λ Λ K.F z) (d.hom₂ (single f 1))
  rw [map_sub] at h
  simpa [Cells.pull_apply] using h

end SHIGURE.Diagnostic.Deformation
