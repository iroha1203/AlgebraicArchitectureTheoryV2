import Formal.SHIGURE.Part5.Diagnostics.HodgeKernel

/-!
# 定理16.16　Hodge の直交直和分解

## Implementation notes

本文の有限次元内積空間と隣接する微分を任意の次数で扱う。
直交性を mathlib の `Submodule.IsOrtho` で表し、三つの部分空間の和が全空間を
覆うことと、各成分を直交射影で回収できることを分けて示す。
微分や随伴の原像には核の分だけ自由度があるので、一意性は像の元について述べる。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge
variable {𝕜 U V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
  (a : U →ₗ[𝕜] V) (b : V →ₗ[𝕜] W)

/-- 定理16.16 の三対の直交性。微分像と随伴像の直交に本文の複体条件を使う。 -/
theorem decomposition_isOrtho (h : b.comp a = 0) :
    a.range ⟂ harmonic a b ∧ harmonic a b ⟂ b.adjoint.range ∧ a.range ⟂ b.adjoint.range := by
  have ho : a.range ⊔ b.adjoint.range ⟂ harmonic a b := by
    rw [harmonic_eq_orthogonal]
    exact Submodule.isOrtho_orthogonal_right _
  refine ⟨ho.mono_left le_sup_left, (ho.mono_left le_sup_right).symm, ?_⟩
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
  rw [LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, h, LinearMap.zero_apply,
    inner_zero_left]

/-- 定理16.16 の全空間を覆う和。有限次元性から二つの像の和に直交補空間がある。 -/
theorem decomposition_sup_eq_top :
    a.range ⊔ harmonic a b ⊔ b.adjoint.range = ⊤ := by
  rw [sup_right_comm, harmonic_eq_orthogonal]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- 定理16.16 の成分の読取り。複体条件下で各部分空間の元を足すと、
三対の直交性により各成分がその和の直交射影に一致する。 -/
theorem decomposition_projections (h : b.comp a = 0) {x y z : V}
    (hx : x ∈ a.range) (hy : y ∈ harmonic a b) (hz : z ∈ b.adjoint.range) :
    a.range.starProjection (x + y + z) = x ∧
      (harmonic a b).starProjection (x + y + z) = y ∧
      b.adjoint.range.starProjection (x + y + z) = z := by
  obtain ⟨hxy, hyz, hxz⟩ := decomposition_isOrtho a b h
  exact ⟨Submodule.eq_starProjection_of_mem_orthogonal' hx
      (Submodule.add_mem _ (hxy.ge hy) (hxz.ge hz)) (add_assoc x y z),
    Submodule.eq_starProjection_of_mem_orthogonal' hy
      (Submodule.add_mem _ (hxy.le hx) (hyz.ge hz)) (by rw [add_comm x y, add_assoc]),
    Submodule.eq_starProjection_of_mem_orthogonal' hz
      (Submodule.add_mem _ (hxz.le hx) (hyz.le hy)) (add_comm (x + y) z)⟩

/-- 定理16.16 の直和分解。本文の有限次元性と複体条件のもとで、
任意の次数の任意の元に対し、微分像・調和空間・随伴像の三成分が一意に定まる。 -/
theorem existsUnique_decomposition (h : b.comp a = 0) (v : V) :
    ∃! t : a.range × harmonic a b × b.adjoint.range, (t.1 : V) + t.2.1 + t.2.2 = v := by
  have hv : v ∈ a.range ⊔ harmonic a b ⊔ b.adjoint.range := by
    rw [decomposition_sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨_, hxy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hxy
  refine ⟨(⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩), rfl, ?_⟩
  rintro ⟨u, w, t⟩ he
  change (u : V) + w + t = x + y + z at he
  have huwt := decomposition_projections a b h u.property w.property t.property
  rw [he] at huwt
  obtain ⟨px, py, pz⟩ := decomposition_projections a b h hx hy hz
  exact Prod.ext (Subtype.ext (huwt.1.symm.trans px))
    (Prod.ext (Subtype.ext (huwt.2.1.symm.trans py)) (Subtype.ext (huwt.2.2.symm.trans pz)))

/-- 定理16.16 の直交分解に用いるエネルギー等式。本文と引数を逆にした内積でも、
複素係数でも虚部が消え、両ノルムの平方和そのものが得られる。 -/
theorem inner_laplacian (x : V) : ⟪x, laplacian a b x⟫_𝕜 =
    (‖a.adjoint x‖ : 𝕜) ^ 2 + (‖b x‖ : 𝕜) ^ 2 := by
  rw [laplacian_apply,inner_add_right,← LinearMap.adjoint_inner_left a,
    LinearMap.adjoint_inner_right b,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]

end SHIGURE.Diagnostic.Hodge
