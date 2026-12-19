import Formal.SHIGURE.Part5.Arithmetic.SpectralMul

/-!
# 定理C.7　核の直交補への微分の制限

## Implementation notes

微分の終域を保ったまま始域を核の直交補に制限する。
この制限と元の微分から得られる Gram 作用素の始域は異なるため、
`spectrumProduct_comp` で合成順序を交換し、共通の終域上で比較する。
包含の随伴は直交射影であり、射影で除かれる成分は微分で消える。
-/

open scoped InnerProductSpace

namespace SHIGURE.IntegerRegulator

variable {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    (a : U →ₗ[ℝ] V)

/-- 定理C.7 の制限写像の単射性。核との交わりが零であることは本文の正定値性による。 -/
theorem restrict_ker_orthogonal_injective :
    Function.Injective (a.comp (LinearMap.ker a)ᗮ.subtype) :=
  LinearMap.injective_domRestrict_iff.mpr (LinearMap.ker a).orthogonal_disjoint.symm.eq_bot

variable [FiniteDimensional ℝ U]

/-- 定理C.7 の体積計算で使う直交射影と微分の関係。本文の有限次元性から射影を得る。 -/
theorem apply_ker_orthogonalProjection (x : U) :
    a ((LinearMap.ker a)ᗮ.orthogonalProjection x) = a x := by
  rw [Submodule.coe_orthogonalProjection_apply, Submodule.starProjection_orthogonal_val,
    map_sub, LinearMap.mem_ker.mp ((LinearMap.ker a).starProjection_apply_mem x), sub_zero]

/-- 定理C.7 の制限写像の像。本文の任意の正定値内積に対する直交射影から全射性を得る。 -/
theorem range_restrict_ker_orthogonal :
    LinearMap.range (a.comp (LinearMap.ker a)ᗮ.subtype) = LinearMap.range a := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(LinearMap.ker a)ᗮ.orthogonalProjection x, apply_ker_orthogonalProjection a x⟩

variable [FiniteDimensional ℝ V]

/-- 定理C.7 の η と制限写像の Gram 作用素の比較。本文の有限次元実内積空間で
核の直交補に制限するので、単射性や階数について追加の仮定を要しない。 -/
theorem eta_restrict :
    eta (a.comp (LinearMap.ker a)ᗮ.subtype) = eta a := by
  have h : (LinearMap.ker a)ᗮ.subtype.adjoint =
      (LinearMap.ker a)ᗮ.orthogonalProjection.toLinearMap := by
    symm
    exact (LinearMap.eq_adjoint_iff _ _).mpr fun x y =>
      Submodule.inner_orthogonalProjection_eq_of_mem_right y x
  rw [eta_eq, eta_eq, spectrumProduct_comp, spectrumProduct_comp a.adjoint a,
    LinearMap.adjoint_comp, h]
  apply congrArg spectrumProduct
  exact LinearMap.ext fun y => apply_ker_orthogonalProjection a (a.adjoint y)

end SHIGURE.IntegerRegulator
