import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionCoordinates
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorMap

/-! # The actual two-term complex for Proposition 13.7

## Implementation notes

Use the complex obtained by extending the actual row complex by
zero. This keeps the transition and restriction maps used in the
Milnor sequence, which an abstract cokernel alone would not supply.
-/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Milnor
namespace Pair
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

/-- Integer grading and coefficients as in the tower of (13.2). -/
abbrev complex := regrade.obj (Two.bundle f)

/-- Degree zero has precisely the variables of the original problem. -/
def source : (complex f).X 0 ≃+ A :=
  ((nonnegative (Two.bundle f) (a := 0) (b := 0) rfl).toLinearEquiv.toAddEquiv).trans
    AddEquiv.ulift

/-- Degree one has precisely the row values. -/
def target : (complex f).X 1 ≃+ B :=
  ((nonnegative (Two.bundle f) (a := 1) (b := 1) rfl).toLinearEquiv.toAddEquiv).trans
    AddEquiv.ulift

/-- Recover the original differential under the same identifications. -/
theorem differential (x : (complex f).X 0) :
    target f ((complex f).d 0 1 x) = f (source f x) := by
  let K := (integers.mapHomologicalComplex _).obj (Two.bundle f)
  have eq : (complex f).d 0 1 ≫ (nonnegative (Two.bundle f) (a := 1) (b := 1) rfl).hom =
      (nonnegative (Two.bundle f) (a := 0) (b := 0) rfl).hom ≫
        integers.map ((Two.bundle f).d 0 1) := by
    change (K.extend (ComplexShape.embeddingUpIntGE 0)).d 0 1 ≫ _ = _
    unfold nonnegative
    rw [K.extend_d_eq (ComplexShape.embeddingUpIntGE 0) (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,Category.assoc,Category.assoc,
      Iso.inv_hom_id,Category.comp_id]
    rfl
  rw [Two.bundle_d] at eq
  exact congrArg (fun v : ULift.{0} B => v.down) (ConcreteCategory.congr_hom eq x)

/-- No variables occur in negative degree. -/
theorem lower : Subsingleton ((complex f).X (-1)) :=
  absent _ _ ((ComplexShape.notMem_range_embeddingUpIntGE_iff _ _).mpr (by decide))

/-- There are no further equations after degree one. -/
theorem upper : Subsingleton ((complex f).X 2) := by
  haveI : Subsingleton ((Two.bundle f).X 2) := inferInstanceAs (Subsingleton PUnit.{1})
  exact (coordinates (Two.bundle f) (a := 2) (b := 2) rfl).injective.subsingleton

end Pair

end SHIGURE.Protocol
