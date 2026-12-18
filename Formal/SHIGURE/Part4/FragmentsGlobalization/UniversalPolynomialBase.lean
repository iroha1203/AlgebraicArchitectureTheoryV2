import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTriangle

/-! # Concentration of the first two vertices in transitivity -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory Transitivity KaehlerDifferential
variable {k : Type u} [CommRing k] {B U : CommAlgCat.{u} k} (g : B →ₐ[k] U)

/-- Derived extension of the polynomial cotangent complex has only degree zero.
Projectivity is required for the module before scalar extension. -/
theorem lower {ι : Type u} (e : MvPolynomial ι k ≃ₐ[k] B)
    (h : Projective (ModuleCat.of B Ω[B⁄k])) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((derivedBaseChange g).homology i) := by
  letI := HasDerivedCategory.standard (ModuleCat.{u} B)
  haveI := Cotangent.cochain_isKProjective B
  letI := baseAdditive g
  exact concentrated (ModuleCat.extendScalars g.toRingHom) (ModuleCat.of B Ω[B⁄k])
    (Cotangent.polynomialIso B e) i hi

/-- The absolute polynomial algebra gives a single module in degree zero. -/
theorem middle {ι : Type u} (e : MvPolynomial ι k ≃ₐ[k] U) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((Cotangent.cochain U).homology i) := by
  letI := HasDerivedCategory.standard (ModuleCat.{u} U)
  apply (vanishing _ _).mp
  apply IsZero.of_iso _ ((homologyFunctor _ i).mapIso (Cotangent.polynomialIso U e))
  apply (vanishing _ _).mpr
  apply HomologicalComplex.ExactAt.isZero_homology
  exact ShortComplex.exact_of_isZero_X₂ _ (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of U Ω[U⁄k]) i hi)

end SHIGURE.Universal
