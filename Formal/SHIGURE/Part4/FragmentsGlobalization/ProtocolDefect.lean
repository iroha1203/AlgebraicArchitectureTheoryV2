import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPrimitives

/-! # The signed second column representing the Milnor class -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol Milnor CountableTower CountableTower.Tower
namespace Prefix
variable (b : ℕ → ℤ)

/-- The actual comparison (13.3) on the protocol equations. -/
abbrev totalMap := toTotal level restriction cutMap (integer_compatible _)

/-- The two-column cocycle of the chosen right hand side. -/
abbrev original := onCycles totalMap 1 (rightHand b)

/-- Subtracting the total differential leaves the negative shift difference. -/
def defect : Closed (productComplex level restriction) 0 := by
  refine ⟨-(degreeTower level restriction 0).phi (primitives b),?_⟩
  apply (product_closed level restriction (show (0:ℤ)+1=1 from rfl) _).mpr
  have hz := ((closed_iff level restriction 1 (original b).val).mp (original b).property).2
  have h := DFunLike.congr_fun (prodMap_phi (degreeD level restriction 0 1)) (primitives b)
  change productD level restriction 0 1 _ =
    (degreeTower level restriction 1).phi (productD level restriction 0 1 (primitives b)) at h
  rw [map_neg,h,primitives_d]
  change (degreeTower level restriction 1).phi (fun n => (cutMap n).f 1 (rightHand b).val) =
    productD level restriction 0 1 0 at hz
  rw [hz,map_zero,neg_zero]

/-- The two representatives differ by the actual total differential of (s,0). -/
theorem defect_class :
    project _ 1 (original b) =
      project _ 1 (insertSecond level restriction 1 (defect b)) := by
  rw [project_eq _ 1 (1-1) (sub_add_cancel 1 1),differential_iff]
  refine ⟨primitives b,0,?_,?_⟩
  · change productD level restriction 0 1 _ =
      (show Terms level restriction 1 from fun n => (cutMap n).f 1 (rightHand b).val) - 0
    rw [sub_zero,primitives_d]
  · change _ = (0 : Terms level restriction 0) -
      (-(degreeTower level restriction 0).phi (primitives b))
    rw [map_zero,sub_zero,zero_sub,neg_neg]
    rfl

end Prefix

end SHIGURE.Protocol
