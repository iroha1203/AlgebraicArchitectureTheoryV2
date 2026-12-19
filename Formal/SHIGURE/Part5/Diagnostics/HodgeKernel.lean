import Formal.SHIGURE.Part5.Diagnostics.HodgeBase

/-!
# 定理16.16　調和空間の核表示

## Implementation notes

内積の正定値性によって、二つのノルムの平方が同時に消えることを使う。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge
variable {𝕜 U V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
  (a : U →ₗ[𝕜] V) (b : V →ₗ[𝕜] W)

/-- 定理16.16 の調和空間の元の特徴づけ。 -/
theorem harmonic_iff (x : V) :
    x ∈ harmonic a b ↔ b x = 0 ∧ a.adjoint x = 0 := by
  rw [mem_harmonic]
  constructor
  · intro h
    have e := energy a b x
    rw [h,inner_zero_left,map_zero] at e
    have hz := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp e.symm
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hz.2),norm_eq_zero.mp (sq_eq_zero_iff.mp hz.1)⟩
  · rintro ⟨hx,hy⟩
    rw [laplacian_apply,hx,hy,map_zero,map_zero,add_zero]

/-- 定理16.16 のラプラシアンの核は二つの核の交わりである。 -/
theorem ker_laplacian :
    (laplacian a b).ker = b.ker ⊓ a.adjoint.ker :=
  Submodule.ext (harmonic_iff a b)

/-- 定理16.16 の調和空間は二つの像の和の直交補空間。 -/
theorem harmonic_eq_orthogonal :
    harmonic a b = (a.range ⊔ b.adjoint.range)ᗮ := by
  ext x
  rw [harmonic_iff,Submodule.mem_orthogonal]
  constructor
  · rintro ⟨hb,ha⟩ _ hy
    obtain ⟨_,⟨u,rfl⟩,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [inner_add_left,← LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_left,
      ha,hb,inner_zero_right,inner_zero_right,add_zero]
  · intro h
    constructor
    · have e := h (b.adjoint (b x)) (Submodule.mem_sup_right ⟨b x,rfl⟩)
      rw [LinearMap.adjoint_inner_left] at e
      exact inner_self_eq_zero.mp e
    · have e := h (a (a.adjoint x)) (Submodule.mem_sup_left ⟨a.adjoint x,rfl⟩)
      rw [← LinearMap.adjoint_inner_right a] at e
      exact inner_self_eq_zero.mp e

end SHIGURE.Diagnostic.Hodge
