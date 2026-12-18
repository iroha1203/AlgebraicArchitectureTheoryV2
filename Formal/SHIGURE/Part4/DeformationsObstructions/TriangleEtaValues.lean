import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleTwoLaws
import Mathlib.Topology.Instances.ZMod

/-! # The basis of the conormal sheaf with nilpotent residual (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite

/-- Include the line of multiples of η in the ambient ring. -/
def basis : ZMod 2 →+ Ring :=
  (Ideal.span ({eta} : Set Ring)).toAddSubgroup.subtype.comp etaIdealEquiv.toAddMonoidHom

/-- In this basis one represents the given primitive residual. -/
theorem basis_one : basis 1 = eta := rfl

/-- Different coefficients are distinguished in the ambient ring. -/
theorem basis_injective : Function.Injective basis :=
  fun _ _ e => etaIdealEquiv.injective (Subtype.ext e)

/-- The coefficient function used to read multiples of η. -/
def coefficient (y : Ring) : ZMod 2 := y.2.snd

/-- Every ideal value is recovered from its coefficient. -/
theorem recover {y : Ring} (h : y ∈ Ideal.span ({eta} : Set Ring)) :
    basis (coefficient y) = y :=
  congrArg Subtype.val (etaIdealEquiv.apply_symm_apply ⟨y,h⟩)

end SHIGURE.Triangle
