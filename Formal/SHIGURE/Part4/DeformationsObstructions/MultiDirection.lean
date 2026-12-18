import Formal.SHIGURE.Part4.DeformationsObstructions.MultiEvaluation
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiJacobian

/-! # The Jacobian on each relation in Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)

/-- The differential in the conormal complex evaluates to the first
coefficient of the polynomial on every relation. The sum over the
coordinate basis is finite by the presentation hypothesis. -/
theorem jacobian_apply [Fintype ι] (v : Ambient ι k) (x : S.toExtension.ker) :
    read S (jacobian S v) x = (terms (center S) x.val).d v := by
  rw [directional]
  change Conormal.dual S.toExtension k (frame S v) (Extension.Cotangent.mk x) = _
  rw [Conormal.dual_apply]
  change ((Conormal.polynomialBasis S).constr A v)
    ((Conormal.complex S.toExtension).d 1 0 (Extension.Cotangent.mk x)) = _
  rw [Module.Basis.constr_apply_fintype,Module.Basis.equivFun_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Conormal.polynomial_d_mk,Algebra.smul_def,center_eval]
  rfl

end SHIGURE.Mixed
