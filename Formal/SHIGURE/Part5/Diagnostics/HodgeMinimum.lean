import Formal.SHIGURE.Part5.Diagnostics.HodgeKernel

/-!
# 定理16.16　閉元の調和射影と最小残差

## Implementation notes

本文の任意次数で隣り合う微分を `a`、`b` とする。実・複素の有限次元内積空間を
`RCLike` 上で一括して扱う。調和射影との差を二つの像の和に分解し、閉性から
余完全成分を消す。最小値には達成も含む `IsLeast` を使う。`a` の核が非自明でも
使えるように、補正の原像 `c₀` は存在だけを示す。
-/

open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.Diagnostic.Hodge

variable {𝕜 U V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
  (a : U →ₗ[𝕜] V) (b : V →ₗ[𝕜] W)

/-- 定理16.16 の閉元の分解。本文の複体条件 `h` と閉性 `hg` により、
調和射影を引いた差が前の微分の像に入る。 -/
theorem exists_eq_add_harmonicProjection (h : b.comp a = 0) (g : V) (hg : b g = 0) :
    ∃ c₀ : U, g = a c₀ + (harmonic a b).starProjection g := by
  have horth : (harmonic a b)ᗮ = a.range ⊔ b.adjoint.range := by
    rw [harmonic_eq_orthogonal, Submodule.orthogonal_orthogonal]
  have hdiff : g - (harmonic a b).starProjection g ∈ (harmonic a b)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal g
  rw [horth] at hdiff
  obtain ⟨_, ⟨c₀, rfl⟩, _, ⟨w, rfl⟩, heq⟩ := Submodule.mem_sup.mp hdiff
  have hclosed := ((harmonic_iff a b _).mp ((harmonic a b).starProjection_apply_mem g)).1
  have hzero : b (a c₀) = 0 := LinearMap.congr_fun h c₀
  have hw := congrArg b heq
  rw [map_add, hzero, zero_add, map_sub, hg, hclosed, sub_zero] at hw
  have hvanish : b.adjoint w = 0 := by
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    rw [LinearMap.adjoint_inner_left, hw, inner_zero_right]
  rw [hvanish, add_zero] at heq
  exact ⟨c₀, sub_eq_iff_eq_add.mp heq.symm⟩

/-- 定理16.16 のピタゴラス等式。閉元の分解 `h₀` は
`exists_eq_add_harmonicProjection` が与え、任意の補正 `c` と比較できる。 -/
theorem norm_sub_sq_eq {g : V} {c₀ : U} (h₀ : g = a c₀ + (harmonic a b).starProjection g)
    (c : U) :
    ‖g - a c‖ ^ 2 = ‖(harmonic a b).starProjection g‖ ^ 2 + ‖a (c₀ - c)‖ ^ 2 := by
  have heq : g - a c = (harmonic a b).starProjection g + a (c₀ - c) := by
    rw [map_sub, ← add_sub_assoc, add_comm _ (a c₀), ← h₀]
  have hadj := ((harmonic_iff a b _).mp ((harmonic a b).starProjection_apply_mem g)).2
  have horth : ⟪(harmonic a b).starProjection g, a (c₀ - c)⟫_𝕜 = 0 := by
    rw [← LinearMap.adjoint_inner_left, hadj, inner_zero_left]
  rw [heq, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- 定理16.16 の最小残差等式。本文の有限次元内積複体で、複体条件 `h` と
コサイクル条件 `hg` の下、調和成分のノルムが残差の最小値として達成される。 -/
theorem isLeast_norm_sub (h : b.comp a = 0) (g : V) (hg : b g = 0) :
    IsLeast (Set.range (fun c => ‖g - a c‖)) ‖(harmonic a b).starProjection g‖ := by
  obtain ⟨c₀, h₀⟩ := exists_eq_add_harmonicProjection a b h g hg
  constructor
  · exact ⟨c₀, congrArg norm (sub_eq_iff_eq_add'.mpr h₀)⟩
  · rintro _ ⟨c, rfl⟩
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_eq a b h₀ c]
    exact le_add_of_nonneg_right (sq_nonneg _)

end SHIGURE.Diagnostic.Hodge
