import Formal.SHIGURE.Part5.Diagnostics.HodgeKernel

/-!
# 定理16.16　標準平面での調和条件

## Implementation notes

系16.16a 末尾の実平面で微分の随伴を計算し、調和元とせん断後の元を区別する。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge
namespace Plane

/-- 系16.16a の標準内積を入れた二次元実空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 2)

/-- 系16.16a の第一座標への微分。 -/
def axis : ℝ →ₗ[ℝ] Space := LinearMap.toSpanSingleton ℝ Space (EuclideanSpace.single 0 1)

/-- 系16.16a での微分の座標。 -/
theorem axis_apply (t : ℝ) : axis t = t • EuclideanSpace.single 0 1 := rfl

/-- 系16.16a の微分の随伴は第一座標を読む。 -/
theorem adjoint_apply (v : Space) : axis.adjoint v = v 0 := by
  have h := LinearMap.adjoint_inner_right axis 1 v
  rw [axis_apply, one_smul, EuclideanSpace.inner_single_left] at h
  simpa using h

/-- 系16.16a の実平面での調和条件。 -/
theorem harmonic_axis (v : Space) : v ∈ harmonic axis (0 : Space →ₗ[ℝ] ℝ) ↔ v 0 = 0 := by
  rw [harmonic_iff,adjoint_apply,LinearMap.zero_apply,eq_self,true_and]

/-- 系16.16a の第二座標ベクトルは調和元。 -/
theorem second_harmonic :
    EuclideanSpace.single 1 1 ∈ harmonic axis (0 : Space →ₗ[ℝ] ℝ) := by
  rw [harmonic_axis,EuclideanSpace.single_apply,if_neg (by decide)]

/-- 系16.16a のせん断後のベクトルは調和元ではない。 -/
theorem sum_not_harmonic :
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 ∉ harmonic axis (0 : Space →ₗ[ℝ] ℝ) := by
  rw [harmonic_axis]
  simp [EuclideanSpace.single_apply]

end Plane

end SHIGURE.Diagnostic.Hodge
