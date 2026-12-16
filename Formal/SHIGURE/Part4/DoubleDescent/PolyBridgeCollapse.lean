import Formal.SHIGURE.Part4.DoubleDescent.PolyBridgeEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclRecovery

/-! # Recovery of a noninvertible polynomial state map in the coefficient model -/

noncomputable section
namespace SHIGURE.PolyBridge.Example
open CategoryTheory PolyDecl.Example

/-- The original three-sort polynomial model rebuilt from its declarations. -/
def model := realize data

/-- The comparison to the specified zero operations and quantity. -/
def identify : decompose model ≅ data := eqToIso (decompose_realize data)

/-- Lift the collapse to an actual polynomial model endomorphism. -/
def lifted : model ⟶ model :=
  (homEquiv model model).symm (identify.hom ≫ collapse ≫ identify.inv)

/-- The whole noninvertible state map is recovered under the specified identification. -/
theorem recovered_collapse :
    identify.inv ≫ readHom lifted ≫ identify.hom = collapse ∧ ¬ IsIso lifted := by
  have h : readHom lifted = identify.hom ≫ collapse ≫ identify.inv :=
    (homEquiv model model).apply_symm_apply _
  have eq : identify.inv ≫ readHom lifted ≫ identify.hom = collapse := by
    rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  refine ⟨eq, fun i => (recovered (DeclarationCover.identity _)).2 ?_⟩
  haveI : IsIso (readHom lifted) :=
    (PolyBridge.fields (P := presentation) (fun _ => 1)
      PolynomialRealizations.SheafPolynomialBasicExamples.zeroBounds _ _).map_isIso lifted
  rw [← eq]
  infer_instance

end SHIGURE.PolyBridge.Example
