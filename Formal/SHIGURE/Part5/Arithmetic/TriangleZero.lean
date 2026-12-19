import Formal.SHIGURE.Part5.Arithmetic.Triangle

/-!
# 例C.8　無面向き付き三角形の零次調和レギュレータ

## Implementation notes

整数微分の核から定数ベクトルの整数倍を取り出す。実微分の核だけでは
格子の刻みが決まらないため、定理C.7 の `cycleLattice_eq` で整数格子に移す。
直前の項が零なので、閉元格子の体積を計算すれば調和レギュレータが求まる。
-/

open Module
open scoped InnerProductSpace
namespace SHIGURE.IntegerRegulator.Two
open SHIGURE.Diagnostic Lattice

/-- 例C.8 の整数閉元の計算。本文の頂点差が零であることは三頂点の値の一致を意味する。 -/
theorem ker_triangle :
    LinearMap.ker triangle.mulVecLin = Submodule.span ℤ {fun _ => (1 : ℤ)} := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, triangle_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h₁ : x 1 = x 0 := sub_eq_zero.mp (congrFun h 0)
    have h₂ : x 0 = x 2 := sub_eq_zero.mp (congrFun h 2)
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp [h₁, h₂]
  · rintro ⟨r, rfl⟩
    funext i
    fin_cases i <;> simp

/-- 例C.8 の零次閉元格子。本文の整数基底と `ker_triangle` を用い、
定理C.7 の実微分の核に入る整数元を同定する。 -/
theorem cycles_zero_triangle :
    (metric triangle).cycles 0 = Submodule.span ℤ
      {embed (complex triangle) 0 ((metric triangle).coord 0) (fun _ => (1 : ℤ))} := by
  refine (cycleLattice_eq (complex triangle) 0 ((metric triangle).coord 0)
    ((metric triangle).coord 1) (basis triangle 1)).trans ?_
  rw [zero_add, Three.d_zero]
  change (LinearMap.ker triangle.mulVecLin).map _ = _
  rw [ker_triangle, Submodule.map_span, Set.image_singleton]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 例C.8 の標準内積の計算用補題。指定整数基底の像の正規直交性は
二項複体の `orthonormal` から得られ、頂点と辺の両方に適用できる。 -/
theorem inner_ones (f : (Fin 3 → ℤ) →ₗ[ℤ] E)
    (ho : Orthonormal ℝ (fun i => f (Pi.basisFun ℤ (Fin 3) i))) :
    ⟪f (fun _ => 1), f (fun _ => 1)⟫_ℝ = 3 := by
  have h : (fun _ : Fin 3 => (1 : ℤ)) = ∑ i, Pi.basisFun ℤ (Fin 3) i := by
    funext i
    simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
  rw [h, map_sum]
  simpa using ho.inner_sum (fun _ => 1) (fun _ => 1) Finset.univ

/-- 例C.8 の格子体積の計算用補題。補題C.6 の離散格子が非零元一つで生成されるとき、
その元を整数基底として `volume_eq_content` に渡す。 -/
theorem volume_of_span_singleton [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (x : E)
    (h : L = Submodule.span ℤ {x}) (hx : x ≠ 0) :
    volume L = Real.sqrt ⟪x, x⟫_ℝ := by
  let v : Fin 1 → E := fun _ => x
  have hr : LinearIndependent ℝ v := .of_subsingleton 0 hx
  have hi : LinearIndependent ℤ v := hr.restrict_scalars' ℤ
  have he : L = Submodule.span ℤ (Set.range v) := by
    rw [Set.range_unique]
    exact h
  clear h
  subst L
  rw [volume_eq_content _ (Basis.span hi), content_eq, Matrix.det_fin_one, Matrix.gram_apply,
    Basis.span_apply]

/-- 例C.8 の R₀。本文の標準内積は `orthonormal`、直前の項が零であることは
`outside` から得て、定理C.7 の閉元の体積公式を適用する。 -/
theorem regulator_zero_triangle : (metric triangle).regulator 0 = Real.sqrt 3 := by
  haveI := outside triangle (0-1) (by decide)
  have hv := (metric triangle).volume_cycles 0
  rw [Metric.satVol_eq_one_of_prev, one_mul] at hv
  let f : (Fin 3 → ℤ) →ₗ[ℤ] (metric triangle).Space 0 :=
    embed (complex triangle) 0 ((metric triangle).coord 0)
  have h := inner_ones f (orthonormal triangle 0)
  have hn : f (fun _ => 1) ≠ 0 := by
    intro e
    rw [e, inner_zero_left] at h
    norm_num at h
  rw [← hv, volume_of_span_singleton _ _ cycles_zero_triangle hn]
  exact congrArg Real.sqrt h

end SHIGURE.IntegerRegulator.Two
