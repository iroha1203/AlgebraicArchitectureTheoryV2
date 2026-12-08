import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointScalarProbe
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartChanges

/-! # Read the intrinsic scalar probe in any prescribed-rank frames -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies
open scoped Matrix

namespace EndpointScalarProbe

variable {X : Scheme.{u}} {M N : X.Modules} {m n : ℕ}
  (probe : EndpointScalarProbe M N)
  (source : Marked.freeModuleSheaf X m ≅ M)
  (target : Marked.freeModuleSheaf X n ≅ N)

/-- Apply the rectangular matrix to the transported coordinates of the seed
and read the result by the transported linear functional. -/
def framedValue (h : M ⟶ N) : Γ(X, ⊤) :=
  let seed := freeModuleSheafSectionsEquiv X ⊤ m
    ((probe.seed ≫ source.inv).val.app (op ⊤) (1 : Γ(X, ⊤)))
  let output := freeChartLinearMapMatrixEquiv source target h *ᵥ seed
  (target.hom ≫ probe.readout).val.app (op ⊤) ((freeModuleSheafSectionsEquiv X ⊤ n).symm output)

/-- The actual matrix action on the seed and its output functional reads
precisely the intrinsic scalar, in arbitrary independent frames. -/
theorem framedValue_eq_value (h : M ⟶ N) : probe.framedValue source target h = probe.value h := by
  unfold EndpointScalarProbe.framedValue
  dsimp only
  rw [freeChartLinearMapMatrixEquiv_apply, ← freeSheafLinearMapMatrix_section,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have maps : (((probe.seed ≫ source.inv) ≫ (source.hom ≫ h ≫ target.inv)) ≫
      (target.hom ≫ probe.readout)) = probe.seed ≫ h ≫ probe.readout := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
  exact congrArg (fun k => k.val.app (op ⊤) (1 : Γ(X, ⊤))) maps

end EndpointScalarProbe
end SHIGURE.PolynomialRealizations
