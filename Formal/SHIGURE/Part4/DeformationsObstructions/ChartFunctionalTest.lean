import Formal.SHIGURE.Part4.DeformationsObstructions.ChartRestriction
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareExamples

/-! # A constant equation detected by conormal evaluation -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Algebra SquareZero
open scoped Ideal.Quotient
namespace Relation.Test


/-- The ideal at the origin over the residue field includes the relation 2. -/
def ideal : Ideal (MvPolynomial Unit ℤ) :=
  RingHom.ker (MvPolynomial.aeval (R := ℤ) (fun _ : Unit => (0 : ZMod 2)))

/-- Reduction annihilates the integer two. -/
def equation : ideal :=
  ⟨2, by
    rw [ideal,RingHom.mem_ker,map_ofNat]
    decide⟩

/-- The origin defines a point of the quotient. -/
def origin : (MvPolynomial Unit ℤ ⧸ ideal) →ₐ[ℤ] ZMod 2 :=
  Ideal.Quotient.liftₐ ideal (MvPolynomial.aeval (R := ℤ) (fun _ : Unit => (0 : ZMod 2)))
    (fun _ h => h)

/-- The residue field is an algebra via evaluation at the origin. -/
local instance action : Algebra (MvPolynomial Unit ℤ ⧸ ideal) (ZMod 2) := origin.toAlgebra
/-- The point respects the original integer action. -/
local instance tower : IsScalarTower ℤ (MvPolynomial Unit ℤ ⧸ ideal) (ZMod 2) :=
  IsScalarTower.of_algebraMap_eq' origin.comp_algebraMap.symm

/-- The polynomial lift detects two while the zero functional kills the
same equation in the same square-zero kernel. -/
theorem detects :
    let e := restrict ideal ℤ modTwo (ZMod.castHom_surjective (by decide : 2 ∣ 4)) four_square
    let F := ambient (quotientGenerators ideal) four
    (e (Extension.Cotangent.map F) equation).val = (2 : ZMod 4) ∧
      e (Extension.Cotangent.map F) equation ≠ e 0 equation := by
  intro e F
  have he : (e (Extension.Cotangent.map F) equation).val = (2 : ZMod 4) := by
    dsimp only [e]
    rw [restrict_map]
    exact map_ofNat F.toAlgHom 2
  refine ⟨he, fun q => ?_⟩
  rw [q,map_zero] at he
  exact (by decide : (0 : ZMod 4) ≠ 2) he

end Relation.Test

end SHIGURE.AffineReduction
