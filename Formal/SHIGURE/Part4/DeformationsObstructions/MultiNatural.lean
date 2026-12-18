import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPoint

/-! # Changing the presentation of A in Theorem 12.16(4) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra SquareZero
variable {k A B ι : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A k] [IsScalarTower k A k] [Algebra k B]
  {L : TopLine k B}
namespace Based
variable (y : Based L A) (S : Generators k A ι)

variable {κ : Type u} (U : Generators k A κ)

/-- The coordinate version of the presentation comparison from Lemma C.1. -/
def compare : Obstruction U ≃ₗ[A] Obstruction S :=
  (comparison U).trans ((Conormal.presentationPullEquiv k S U).trans (comparison S).symm)

omit [IsScalarTower k A k] in
/-- The two classes correspond for the very same lower-order point.
The choice of an ambient map between presentations is immaterial. -/
theorem compare_specified :
    compare S U (y.specified U) = y.specified S := by
  letI := y.point.toAlgebra
  letI : IsScalarTower k A L.Lower :=
    IsScalarTower.of_algebraMap_eq' y.point.comp_algebraMap.symm
  rw [compare,specified_eq,specified_eq,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply]
  apply congrArg (comparison S).symm
  let u := (Generators.defaultHom S U).toExtensionHom
  change Conormal.pull k u
    (transport U.toExtension y.scalar.symm (SquareZero.specified U L.extension)) =
    transport S.toExtension y.scalar.symm (SquareZero.specified S L.extension)
  rw [← natural]
  exact congrArg _ (SquareZero.specified_natural S U L.extension)

end Based

end SHIGURE.Mixed
