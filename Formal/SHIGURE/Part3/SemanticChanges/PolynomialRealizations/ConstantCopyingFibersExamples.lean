import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ConstantCopyingFibers

/-! # A noninjective residue map for constant copying sheaves

Forgetting a Boolean label identifies two inputs over every residue point.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.Copying

/-- The original Boolean forgetful sheaf map, with two distinct source labels. -/
def booleanForget (S : Scheme.{u}) :
    constantCarrier S (ULift.{u} Bool) ⟶ constantCarrier S PUnit.{u+1} :=
  constantCarrierMap S (fun _ => PUnit.unit)

/-- Actual residue evaluation retains the noninjectivity of the original Boolean forgetful map. -/
theorem booleanForget_residue_not_injective (S : Scheme.{u}) (p : S) :
    ¬ Function.Injective (residueValue (booleanForget S) p) := by
  intro h
  have he : (ULift.up false : ULift.{u} Bool) = ULift.up true := h rfl
  exact Bool.false_ne_true (congrArg ULift.down he)
end SHIGURE.SemanticChanges.BooleanCopying
