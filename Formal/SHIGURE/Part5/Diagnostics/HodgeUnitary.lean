import Formal.SHIGURE.Part5.Diagnostics.HodgeBase

/-!
# 系16.16a　ユニタリ複体同型による調和射影の輸送

## Implementation notes

定理16.16 の任意の次数に隣接する二つの微分を取り、比較の三成分を
`LinearIsometryEquiv` で与える。各成分の始域と終域が異なり得るため、
自己同型のユニタリ群に制限しない。二つの可換式だけでラプラシアンの輸送が
従い、複体条件を使わない。調和空間の像を同定し、mathlib の直交射影の
輸送公式を用いることで、閉元を含む全コチェインで可換性を得る。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Hodge

variable {𝕜 U V U' V' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedAddCommGroup U'] [NormedAddCommGroup V']
  [InnerProductSpace 𝕜 U] [InnerProductSpace 𝕜 V]
  [InnerProductSpace 𝕜 U'] [InnerProductSpace 𝕜 V']
  [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜 U'] [FiniteDimensional 𝕜 V']
  {a : U →ₗ[𝕜] V} {a' : U' →ₗ[𝕜] V'}
  (e : U ≃ₗᵢ[𝕜] U') (f : V ≃ₗᵢ[𝕜] V')

/-- 系16.16a 末尾の随伴の可換式。定理16.16 の有限次元内積空間で、
本文の比較の二成分のユニタリ性と微分との可換性 `ha` から従う。 -/
theorem unitary_adjoint (ha : ∀ u, f (a u) = a' (e u)) (x : V) :
    e (a.adjoint x) = a'.adjoint (f x) := by
  apply ext_inner_right 𝕜
  intro y
  obtain ⟨u, rfl⟩ := e.surjective y
  rw [e.inner_map_map, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
    ← ha, f.inner_map_map]

variable {W W' : Type*}
  [NormedAddCommGroup W] [NormedAddCommGroup W']
  [InnerProductSpace 𝕜 W] [InnerProductSpace 𝕜 W']
  [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 W']
  {b : V →ₗ[𝕜] W} {b' : V' →ₗ[𝕜] W'}
  (g : W ≃ₗᵢ[𝕜] W')

/-- 系16.16a 末尾のラプラシアンの可換式。本文のユニタリ複体同型の
隣接三成分と二つの微分の可換式に `unitary_adjoint` を適用する。 -/
theorem unitary_laplacian (ha : ∀ u, f (a u) = a' (e u)) (hb : ∀ v, g (b v) = b' (f v))
    (x : V) : f (laplacian a b x) = laplacian a' b' (f x) := by
  rw [laplacian_apply, laplacian_apply, map_add, ha, unitary_adjoint e f ha,
    unitary_adjoint f g hb, hb]

/-- 系16.16a の調和元の輸送と反映。本文のユニタリ複体同型の可換式から
得た `unitary_laplacian` と中央成分の単射性による。 -/
theorem unitary_mem_harmonic_iff (ha : ∀ u, f (a u) = a' (e u)) (hb : ∀ v, g (b v) = b' (f v))
    (x : V) : f x ∈ harmonic a' b' ↔ x ∈ harmonic a b := by
  rw [mem_harmonic, mem_harmonic, ← unitary_laplacian e f g ha hb,
    ← map_zero f, f.injective.eq_iff]

/-- 系16.16a の調和空間の同定。本文のユニタリ複体同型の中央成分の全射性で
`unitary_mem_harmonic_iff` を部分空間の等式にする。 -/
theorem unitary_map_harmonic (ha : ∀ u, f (a u) = a' (e u)) (hb : ∀ v, g (b v) = b' (f v)) :
    (harmonic a b).map (f.toLinearEquiv : V →ₗ[𝕜] V') = harmonic a' b' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (unitary_mem_harmonic_iff e f g ha hb x).mpr hx
  · obtain ⟨x, rfl⟩ := f.surjective y
    exact fun hx => ⟨x, (unitary_mem_harmonic_iff e f g ha hb x).mp hx, rfl⟩

/-- 系16.16a 末尾の調和射影の可換式。本文のユニタリ複体同型の仮定から
`unitary_map_harmonic` が与える像への直交射影を計算する。 -/
theorem unitary_harmonicProjection (ha : ∀ u, f (a u) = a' (e u)) (hb : ∀ v, g (b v) = b' (f v))
    (x : V) : f ((harmonic a b).starProjection x) = (harmonic a' b').starProjection (f x) := by
  rw [← unitary_map_harmonic e f g ha hb, Submodule.starProjection_map_apply, f.symm_apply_apply]

end SHIGURE.Diagnostic.Hodge
