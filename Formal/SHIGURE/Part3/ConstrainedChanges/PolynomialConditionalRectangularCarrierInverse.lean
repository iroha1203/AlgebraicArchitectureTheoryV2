import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalAffineIdentification
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRectangularProbeCoordinates

/-! # Both native inverse laws in independent rectangular frames -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory RealizationFamilies

/-- A common free frame sends the carrier identity to the unit matrix for the inverse equations of
Corollary 8.9. -/
private theorem framedIdentityMatrix {X : Scheme.{u}} {M : X.Modules} {m : ℕ}
    (frame : Marked.freeModuleSheaf X m ≅ M) :
    freeChartLinearMapMatrixEquiv frame frame (𝟙 M) = 1 := by
  rw [freeChartLinearMapMatrixEquiv_apply, Category.id_comp, Iso.hom_inv_id]
  exact freeSheafLinearMapMatrix_id X m

variable {X : Scheme.{u}} {M N : X.Modules} {m n : ℕ}
  (source : Marked.freeModuleSheaf X m ≅ M) (target : Marked.freeModuleSheaf X n ≅ N)

/-- Use the source and target frames to translate one matrix product equation into the carrier
retraction required by Corollary 8.9. -/
private theorem framedLeftInverse_iff (f : M ⟶ N) (g : N ⟶ M) :
    freeChartLinearMapMatrixEquiv target source g * freeChartLinearMapMatrixEquiv source target f = 1 ↔
      f ≫ g = 𝟙 M := by
  simpa only [framedIdentityMatrix, one_mul, Category.id_comp] using
    framed_matrix_square_iff source source target source f (𝟙 M) (𝟙 M) g

/-- Both matrix inverse equations give the actual native isomorphism in its
independent prescribed frames. No equality of the two rank labels is needed. -/
def isoOfRectangularMatrices (f : Matrix (Fin n) (Fin m) Γ(X, ⊤))
    (g : Matrix (Fin m) (Fin n) Γ(X, ⊤)) (gf : g * f = 1) (fg : f * g = 1) : M ≅ N where
  hom := (freeChartLinearMapMatrixEquiv source target).symm f
  inv := (freeChartLinearMapMatrixEquiv target source).symm g
  hom_inv_id := (framedLeftInverse_iff source target _ _).mp (by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact gf)
  inv_hom_id := (framedLeftInverse_iff target source _ _).mp (by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact fg)

/-- Both original arrows have inverse matrices in the actual independent frames. -/
theorem framedIsoMatrixInverse (α : M ≅ N) :
    freeChartLinearMapMatrixEquiv target source α.inv *
        freeChartLinearMapMatrixEquiv source target α.hom = 1 ∧
      freeChartLinearMapMatrixEquiv source target α.hom *
        freeChartLinearMapMatrixEquiv target source α.inv = 1 :=
  ⟨(framedLeftInverse_iff source target α.hom α.inv).mpr α.hom_inv_id,
    (framedLeftInverse_iff target source α.inv α.hom).mpr α.inv_hom_id⟩

/-- Reading both arrays of the reconstructed original isomorphism recovers
every original coordinate. -/
theorem isoOfRectangularMatrices_coordinates (f : Matrix (Fin n) (Fin m) Γ(X, ⊤))
    (g : Matrix (Fin m) (Fin n) Γ(X, ⊤)) (gf : g * f = 1) (fg : f * g = 1) :
    endpointProbeChartCoordinates source target (isoOfRectangularMatrices source target f g gf fg) =
      Sum.elim (fun ij => f ij.1 ij.2) (fun ij => g ij.1 ij.2) := by
  funext key
  cases key with
  | inl ij =>
    exact congrArg (fun a : Matrix (Fin n) (Fin m) Γ(X, ⊤) => a ij.1 ij.2)
      ((freeChartLinearMapMatrixEquiv source target).apply_symm_apply f)
  | inr ij =>
    exact congrArg (fun a : Matrix (Fin m) (Fin n) Γ(X, ⊤) => a ij.1 ij.2)
      ((freeChartLinearMapMatrixEquiv target source).apply_symm_apply g)

end SHIGURE.PolynomialRealizations
