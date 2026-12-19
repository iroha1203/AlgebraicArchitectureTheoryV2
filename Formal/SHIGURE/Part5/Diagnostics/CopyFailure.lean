import Formal.SHIGURE.Part5.Diagnostics.CopyFull
import Formal.SHIGURE.Part5.Diagnostics.CopyTriangleAfter
import Mathlib.Algebra.Homology.Homotopy

/-!
# 例16.23　一次の比較だけではホモトピー同値にならない

## Implementation notes

零環では複製で増える加群も零となる。反例でだけ 1 と 0 の相異を仮定し、複製後の二次類で 1 を実現する。全ての比較同型の候補を排除するため、特定の収縮の全射性の失敗にとどめず任意のホモトピー同値を調べる。
-/

open CategoryTheory HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation
variable {K : Cells.{u}} {X : Type u} [Finite X] {T : Type v}

variable (Λ : Type r) [CommRing Λ]

/-- 例16.23 の全支持三角形。一次比較は複製前後の一次コホモロジーの同型。 -/
theorem triangle_first_bijective :
    Function.Bijective (homologyMap (retract triangle () Λ).pull 1).hom :=
  low triangle () Λ 1 (Or.inr rfl)

/-- 例16.23 の全支持三角形。非零環なら複製後には二次の非零類が存在する。 -/
theorem triangle_nonzero [Nontrivial Λ] :
    (triangleAfterEquiv Λ).symm 1 ≠ 0 := by
  intro h
  have e := congrArg (triangleAfterEquiv Λ) h
  rw [LinearEquiv.apply_symm_apply,map_zero] at e
  exact one_ne_zero e

/-- 例16.23 の反例の結論。非零環なら一次比較が同型でも全次数のホモトピー同値はない。 -/
theorem triangle_no_equiv [Nontrivial Λ] :
    IsEmpty (HomotopyEquiv (triangle.cochains Λ) ((cells triangle ()).cochains Λ)) := by
  constructor
  intro e
  obtain ⟨x,h⟩ := (e.toHomologyIso 2).toLinearEquiv.surjective
    ((triangleAfterEquiv Λ).symm 1)
  rw [triangle_two Λ x,map_zero] at h
  exact triangle_nonzero Λ h.symm

end SHIGURE.Diagnostic.Duplicate
