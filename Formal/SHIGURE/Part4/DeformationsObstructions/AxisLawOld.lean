import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawRelation
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawProduct

/-! # The obstruction space at the node in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open FirstOrder FirstOrder.Axes Jet
open scoped Polynomial
variable (k : Type u) [Field k]
open Algebra Conormal

/-- At the origin the original variables act trivially on the coefficient field. -/
theorem acts (i : Fin 2) (m : k) :
    letI := (old k).toAlgebra
    algebraMap (node k).toExtension.Ring (Plane k) (MvPolynomial.X i) • m = 0 := by
  letI := (old k).toAlgebra
  have h : algebraMap (node k).toExtension.Ring (Plane k) (MvPolynomial.X i) =
      coordinate k i :=
    ((node k).algebraMap_apply _).trans (MvPolynomial.aeval_X _ _)
  rw [h, Algebra.smul_def]
  change old k (coordinate k i) * m = 0
  rw [old_zero,zero_mul]

/-- The vanishing first variation of xy kills the full image of the
dual differential in Theorem 12.2. -/
theorem zero_dual :
    letI := (old k).toAlgebra
    dual (node k).toExtension k = 0 := by
  letI := (old k).toAlgebra
  apply LinearMap.ext
  intro f
  apply (readLine _ k (conormal k)).injective
  rw [readLine_apply,conormal_one,LinearMap.zero_apply,map_zero]
  exact evaluate_product _ k f (MvPolynomial.X 0) (MvPolynomial.X 1) (relation k)
    rfl (acts k 0) (acts k 1)

/-- The original obstruction module is one copy of the residue field,
with the action of the coordinate algebra through the origin. -/
def obstructionLine :
    letI := (old k).toAlgebra
    Obstruction (node k).toExtension k ≃ₗ[Plane k] k :=
  letI := (old k).toAlgebra
  survivor _ _ (conormal k) (zero_dual k)

end SHIGURE.AxisLaw
