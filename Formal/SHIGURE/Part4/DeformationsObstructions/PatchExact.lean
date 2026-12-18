import Formal.SHIGURE.Part4.DeformationsObstructions.PatchDifferential
import Formal.SHIGURE.Part4.HomologicalFoundations.FittingIdeal

/-! # Presentation of relative differentials in Theorem 12.21(3) -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra Extension
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V : Type v} {n : ℕ} (F : Fin n → MvPolynomial V B)

variable [Fintype V]

/-- Send a vector of coefficients to the corresponding linear combination
of the differentials of the unlocalized coordinates. -/
def omega : (V → Base F) →ₗ[Base F] KaehlerDifferential B (Base F) :=
  (generators F).toExtension.toKaehler.comp (frame F).symm.toLinearMap

/-- The coordinate vectors are sent to the universal differentials. -/
theorem omega_single [DecidableEq V] (i : V) :
    omega F (Pi.single i 1) = KaehlerDifferential.D B (Base F) (coords F i) := by
  rw [← frame_basis F i,omega,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    Generators.toKaehler_cotangentSpaceBasis,generators_val]

/-- The coordinate differentials generate. -/
theorem omega_surjective : Function.Surjective (omega F) :=
  (generators F).toExtension.toKaehler_surjective.comp (frame F).symm.surjective

/-- Every relation among the coordinate differentials comes from the
transpose of the full Jacobian. -/
theorem exact : Function.Exact (full F (coords F)).transpose.mulVecLin (omega F) := by
  intro x
  change (generators F).toExtension.toKaehler ((frame F).symm x) = 0 ↔ _
  rw [(generators F).toExtension.exact_cotangentComplex_toKaehler]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := onto F y
    exact ⟨a,by rw [← matrix,hy,LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,by rw [← matrix,LinearEquiv.symm_apply_apply]⟩

attribute [local instance] Module.finitePresentation_of_projective in
/-- Finite presentation follows directly from the exact sequence. -/
theorem finite : Module.FinitePresentation (Base F) (KaehlerDifferential B (Base F)) := by
  refine Module.finitePresentation_of_surjective _ (omega_surjective F) ?_
  rw [LinearMap.exact_iff.mp (exact F)]
  rw [← Submodule.map_top]
  exact (Module.Finite.fg_top).map _

end SHIGURE.SmoothPatch
