import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPolynomialBase

/-! # The high vanishing required by Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits DerivedCategory Transitivity KaehlerDifferential
variable {k : Type u} [CommRing k] {B U : CommAlgCat.{u} k} (g : B →ₐ[k] U)

/-- Apply the C.1 transitivity triangle to two polynomial algebras.
There is no restriction on the cardinalities or on the map between them. -/
theorem high {ι κ : Type u} (e : MvPolynomial ι k ≃ₐ[k] B)
    (h : Projective (ModuleCat.of B Ω[B⁄k])) (d : MvPolynomial κ k ≃ₐ[k] U)
    (i : ℤ) (hi : i ≤ -2) :
    IsZero ((Cotangent.cochain (overBase g)).homology i) := by
  letI := HasDerivedCategory.standard (ModuleCat.{u} U)
  apply (vanishing (C := ModuleCat.{u} U) _ _).mp
  exact third (transitivityTriangle g) (transitivity_distinguished g) i
    ((vanishing (Cotangent.cochain U) i).mpr (middle d i (by omega)))
    ((vanishing (derivedBaseChange g) (i+1)).mpr (lower g e h (i+1) (by omega)))

end SHIGURE.Universal
