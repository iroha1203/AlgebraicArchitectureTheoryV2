import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportCompare
import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportExample

/-! # The translated existence test on a nonempty base -/

noncomputable section
namespace SHIGURE.SheafSupport.Example
open AlgebraicGeometry CategoryTheory Copying DeclFields SheafBridge Chapter3.OmittedLaw
open DeclarationContext.Selected

variable (B : Scheme.{0}) [Nonempty B]

/-- The whole-signature test detects the very same possible and impossible
witnesses on the sheaf model of the common sort. -/
theorem written_contrast :
    satisfies (fun _ : Unit => witness .truth) (realize (sample B)) ∧
    ¬ satisfies (fun _ : Unit => witness .falsehood) (realize (sample B)) := by
  rw [satisfies_iff, satisfies_iff]
  exact ⟨fun _ _ => (contrast B).1, fun a => (contrast B).2 (a () le_rfl)⟩

end SHIGURE.SheafSupport.Example
