import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPoint

/-! # The lifting test of Theorem 12.2 for the quotients of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra SquareZero
variable {k A B ι : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A k] [IsScalarTower k A k] [Algebra k B]
  {L : TopLine k B}
namespace Based
variable (y : Based L A) (S : Generators k A ι)

omit [IsScalarTower k A k] in
/-- The class in O tests actual algebra lifts of the fixed lower-order
point. In particular, the pair corrections of a triple are held fixed. -/
theorem specified_zero : y.specified S = 0 ↔ ∃ g : A →ₐ[k] B, L.project.comp g = y.point := by
  letI := y.point.toAlgebra
  rw [specified_eq,map_eq_zero_iff _ (comparison S).symm.injective,
    map_eq_zero_iff _ (transport S.toExtension y.scalar.symm).injective]
  exact atPoint_zero_iff S y.point L.project L.onto L.square_zero

/-- The coefficient and presentation comparison from the Ext group of
the square-zero extension to the scalar Ext group at the original point. -/
def identifyExt (S : Generators k A ι) :
    Cotangent.extGroup (CommAlgCat.of k A)
      (Cotangent.coefficients (CommAlgCat.of k A) y.point L.project L.onto) 1 ≃+
      Cotangent.extGroup (CommAlgCat.of k A) (ModuleCat.of A k) 1 := by
  letI := y.point.toAlgebra
  exact (Cotangent.extOne (CommAlgCat.of k A)
    (Cotangent.coefficients (CommAlgCat.of k A) y.point L.project L.onto) S).trans
    ((transport S.toExtension y.scalar.symm).toAddEquiv.trans
      (Cotangent.toExtOne (CommAlgCat.of k A) (ModuleCat.of A k) S))

omit [IsScalarTower k A k] in
/-- The specified class in O is the image of the specified Ext class of
Theorem 12.2, including its coefficient identification. -/
theorem identify_specified :
    y.identifyExt S (Cotangent.specifiedExt (CommAlgCat.of k A) y.point L.project L.onto) =
      extOne S (y.specified S) := by
  letI := y.point.toAlgebra
  rw [Cotangent.specifiedExt_eq _ _ _ _ S,identifyExt,AddEquiv.trans_apply,
    Cotangent.extOne,AddEquiv.symm_apply_apply]
  rfl

end Based

end SHIGURE.Mixed
