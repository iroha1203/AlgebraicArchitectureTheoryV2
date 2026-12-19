import Formal.SHIGURE.Part5.Arithmetic.TriangleHarmonic

/-!
# 例C.8　三角形の一次調和格子

## Implementation notes

3 倍した辺から周期倍の対角元を引くと整数微分像に入る。調和射影を適用してから 3 で割り、周期 1 の辺を使って射影格子の生成元を得る。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Two
open Matrix Submodule
open scoped InnerProductSpace

/-- 例C.8 の一次の射影格子の候補生成元。 -/
def third : edgeHarmonic := (3 : ℝ)⁻¹ • (⟨_, diagonal_mem⟩ : edgeHarmonic)

/-- 例C.8 の生成元は対角元の三分の一。 -/
theorem third_val : third.val = (3 : ℝ)⁻¹ • edgeEmbed (fun _ => 1) := rfl

/-- 例C.8 で使用する直交射影の零判定。複体条件は Metric.d_comp から得る。 -/
theorem projection_of_range {C : CochainComplex (ModuleCat.{u} ℤ) ℤ}
    (G : Metric C) (n : ℤ) (v : G.Space n) (hv : v ∈ (G.d (n-1) n).range) :
    (Hodge.harmonic (G.d (n-1) n) (G.d n (n+1))).orthogonalProjection v = 0 :=
  Submodule.orthogonalProjection_eq_zero_iff.mpr ((Hodge.decomposition_isOrtho _ _ (G.d_comp n)).1.le hv)

/-- 例C.8 の頂点差は調和射影で消える。 -/
theorem projection_difference (x : Fin 3 → ℤ) :
    edgeHarmonic.orthogonalProjection (edgeEmbed (triangle *ᵥ x)) = 0 := by
  let G := metric triangle
  have he : edgeEmbed (triangle *ᵥ x) ∈ LinearMap.range (G.d (1-1) 1) := by
    refine ⟨embed (complex triangle) 0 (G.coord 0) x, ?_⟩
    change realD (complex triangle) 0 1 (G.coord 0) (G.coord 1)
      (embed _ 0 (G.coord 0) x) = _
    rw [real_d_embed, Three.d_zero]
    rfl
  have h := projection_of_range (metric triangle) 1 (edgeEmbed (triangle *ᵥ x)) he
  exact h

/-- 例C.8 の任意の整数辺の調和射影は周期倍の生成元に等しい。 -/
theorem projection_triangle (z : Fin 3 → ℤ) :
    edgeHarmonic.orthogonalProjection (edgeEmbed z) = (z 0 + z 1 + z 2) • third := by
  let t := z 0 + z 1 + z 2
  let u : Fin 3 → ℤ := fun _ => 1
  have he : (3 : ℤ) • z - t • u ∈ LinearMap.range triangle.mulVecLin := by
    rw [mem_range_triangle_iff]
    simp [t, u]
    ring
  obtain ⟨x,hx⟩ := he
  rw [Matrix.mulVecLin_apply] at hx
  have h := projection_difference x
  rw [hx, map_sub, map_zsmul, map_zsmul, map_sub, map_zsmul, map_zsmul, sub_eq_zero] at h
  let v := (⟨edgeEmbed u, diagonal_mem⟩ : edgeHarmonic)
  rw [show edgeHarmonic.orthogonalProjection (edgeEmbed u) = v from
    Submodule.orthogonalProjection_mem_subspace_eq_self v, ← Int.cast_smul_eq_zsmul ℝ] at h
  norm_num only [Int.cast_ofNat] at h
  change _ = t • ((3 : ℝ)⁻¹ • v)
  rw [smul_comm t, ← h, inv_smul_smul₀ (by norm_num : (3 : ℝ) ≠ 0)]

end Two

end SHIGURE.IntegerRegulator
