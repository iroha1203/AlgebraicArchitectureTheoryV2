import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CountableProductPoints
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic

/-! # Product-ring points for Example 7.10(c)

The finite-support ideal is constructed in the actual countable product ring.
Its properness supplies a maximal ideal containing every coordinate idempotent.
Coordinate evaluations give the second family of points. The Boolean product
is universe polymorphic and has an explicit ring equivalence to the original
product of copies of the two-element field.

## Implementation notes

The ideal and point arguments are shared for arbitrary coefficient fields.
Only the Boolean specialization is used by the copying example. No ultrafilter,
maximal-ideal witness or neighborhood conclusion is supplied as extra input.
-/

universe u

noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

/-- The universe-polymorphic two-element coefficient field of the concrete example. -/
abbrev BooleanField := ULift.{u} (ZMod 2)

/-- The universe-polymorphic presentation of the original product of two-element fields. -/
abbrev BooleanProductRing := ProductRing BooleanField.{u}

/-- Lowering every coefficient recovers the literal original product ring. -/
def booleanProductRingEquiv : BooleanProductRing.{u} ≃+* (ℕ → ZMod 2) :=
  RingEquiv.piCongrRight (fun _ : ℕ => ULift.ringEquiv)

/-- Lowering the product ring reads each original coordinate. -/
@[simp] theorem booleanProductRingEquiv_apply (f : BooleanProductRing.{u}) (n : ℕ) :
    booleanProductRingEquiv f n = (f n).down := rfl

/-- The lifted source labels recover exactly the original natural-number carrier. -/
def naturalLabelsEquiv : ULift.{u} ℕ ≃ ℕ := Equiv.ulift

/-- The lifted target labels recover exactly the original two Boolean labels. -/
def booleanLabelsEquiv : ULift.{u} Bool ≃ Bool := Equiv.ulift

end SHIGURE.SemanticChanges.BooleanCopying
