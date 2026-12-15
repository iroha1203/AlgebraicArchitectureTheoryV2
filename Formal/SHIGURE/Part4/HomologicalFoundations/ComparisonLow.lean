import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonCokernel
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonProjection

/-!
# Low-degree quasi-isomorphisms for the full cotangent complex (C.1)

At zero the neighboring maps are epic and monic. At one, use the actual
cokernel statement proved by lifting and correcting polynomials.
-/

namespace SHIGURE.Cotangent
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Degree zero of the comparison, using surjectivity in degree one. -/
theorem compareStandard_at_zero : QuasiIsoAt (compareStandard A) 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff]
  letI := compareStandard_zero A
  letI := compareStandard_one A
  let φ := (shortComplexFunctor' _ _ 1 0 0).map (compareStandard A)
  letI : Epi φ.τ₁ := compareStandard_one A
  letI : IsIso φ.τ₂ := compareStandard_zero A
  letI : Mono φ.τ₃ := inferInstanceAs (Mono ((compareStandard A).f 0))
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

/-- Degree one of the comparison, using exactness at the normalized term. -/
theorem compareStandard_at_one : QuasiIsoAt (compareStandard A) 1 := by
  rw [quasiIsoAt_iff' _ 2 1 0 (by simp) (by simp)]
  have h : (full A).d 2 1 ≫ (compareStandard A).f 1 = 0 :=
    ModuleCat.hom_ext (LinearMap.ext (toRelation_d_two A))
  letI := compareStandard_zero A
  refine quasiIso_of_cokernel _ ?_ h ?_ (compareStandard_one A)
    (inferInstanceAs (Mono ((compareStandard A).f 0)))
  · change (Conormal.complex (presentation A 0)).d 2 1 = 0
    exact ChainComplex.of_d _ _ _ 1
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact toRelation_exact A

end SHIGURE.Cotangent
