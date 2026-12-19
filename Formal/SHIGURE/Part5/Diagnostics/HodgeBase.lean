import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# 定理16.16　有限次元のラプラシアン

## Implementation notes

任意次数の隣り合う二つの微分を使う。ラプラシアンの核の計算までは複体条件なしで行える。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge
variable {𝕜 U V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
  (a : U →ₗ[𝕜] V) (b : V →ₗ[𝕜] W)

/-- 定理16.16 のラプラシアン。有限次元内積空間での二つの随伴を使う。 -/
def laplacian : V →ₗ[𝕜] V := a.comp a.adjoint + b.adjoint.comp b

/-- 定理16.16 でのラプラシアンの作用。 -/
theorem laplacian_apply (x : V) :
    laplacian a b x = a (a.adjoint x) + b.adjoint (b x) := rfl

/-- 定理16.16 の調和空間。 -/
def harmonic : Submodule 𝕜 V := LinearMap.ker (laplacian a b)

/-- 定理16.16 の調和条件はラプラシアンが消えること。 -/
theorem mem_harmonic (x : V) : x ∈ harmonic a b ↔ laplacian a b x = 0 := Iff.rfl

/-- 定理16.16 のエネルギー等式。複素の場合は内積の実部を取る。 -/
theorem energy (x : V) : RCLike.re ⟪laplacian a b x, x⟫_𝕜 =
    ‖a.adjoint x‖ ^ 2 + ‖b x‖ ^ 2 := by
  rw [laplacian_apply,inner_add_left,← LinearMap.adjoint_inner_right a,
    LinearMap.adjoint_inner_left b,map_add,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K]
  simp

end SHIGURE.Diagnostic.Hodge
