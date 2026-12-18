import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientExact
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolOne
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolZero

/-! # Computing the connecting homomorphism on a lift -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

/-- Regard the homogeneous solution as a closed cochain. -/
def cycle (g : Alternating.Group (away 6)) : Milnor.Closed (D (away 6)) 0 :=
  (Pair.kernelEquiv _).symm g

/-- The overlap cohomology class of a homogeneous solution. -/
def overlap : Alternating.Group (away 6) →+ (D (away 6)).homology 0 :=
  (Pair.kernel _).symm.toAddMonoidHom

/-- The actual representative used by the long exact sequence. -/
theorem overlap_eq (g : Alternating.Group (away 6)) :
    overlap g = Milnor.project _ _ (cycle g) := by
  apply (Pair.kernel (diff (away 6))).injective
  apply Subtype.ext
  rw [Pair.kernel_project]
  change ((Pair.kernel _ ) ((Pair.kernel _).symm g)).val =
    Pair.source _ ((Pair.source _).symm g.val)
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

/-- A pair of local sequences lifting the difference supplies a lift in the complex. -/
theorem lift_image (g : Alternating.Group (away 6)) (x : ℕ → Local) (h : each gap x = g.val) :
    (changeMap gap).f 0 ((Pair.source (diff Local)).symm x) = (cycle g).val := by
  apply (Pair.source (diff (away 6))).injective
  rw [source_map,AddEquiv.apply_symm_apply,h]
  exact ((Pair.source _).apply_symm_apply _).symm

/-- The local derivatives agree with the prescribed global row values. -/
theorem lift_d (x : ℕ → Local) (a : ℕ → ℤ) (h : diff Local x = each diagonal a) :
    (changeMap diagonal).f 1 (Pair.row (diff ℤ) a).val =
      (D Local).d 0 1 ((Pair.source (diff Local)).symm x) := by
  apply (Pair.target (diff Local)).injective
  rw [target_map,Pair.differential,AddEquiv.apply_symm_apply,h]
  exact congrArg (each diagonal) ((Pair.target _).apply_symm_apply _)

end SHIGURE.Coefficient
