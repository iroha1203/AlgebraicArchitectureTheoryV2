import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPoint
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDescend

/-! # Computing the highest coefficient of a relation in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra SquareZero
variable {k A B ι : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A k] [IsScalarTower k A k] [Algebra k B]
  {L : TopLine k B}
namespace Based
variable (y : Based L A) (S : Generators k A ι)

open MvPolynomial
variable (g : ι → B)

/-- An ambient polynomial assignment over the given lower point
defines an actual morphism of extensions in Theorem 12.2. -/
def morphism (h : ∀ i, y.point (S.val i) = L.project (g i)) :
    letI := y.point.toAlgebra
    S.toExtension.Hom L.extension := by
  letI := y.point.toAlgebra
  refine ⟨(aeval g).toRingHom,(aeval g).commutes,fun z => ?_⟩
  have e : L.project.comp (aeval g) = y.point.comp (aeval S.val) := by
    rw [on_generators S _ _ h]
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
  exact (DFunLike.congr_fun e z).trans (congrArg y.point (S.algebraMap_apply z).symm)

/-- Pull the conormal map back to scalar coefficients. -/
def representative (h : ∀ i, y.point (S.val i) = L.project (g i)) : Functional S := by
  letI := y.point.toAlgebra
  exact y.scalar.symm.toLinearMap.comp (Extension.Cotangent.map (y.morphism S g h))

omit [IsScalarTower k A k] in
/-- The representative reads the entire remaining value of every
relation as a scalar multiple of the highest monomial. -/
theorem read_representative (h : ∀ i, y.point (S.val i) = L.project (g i))
    (x : S.toExtension.ker) :
    L.line (read S (y.representative S g h) x) = aeval g x.val := by
  letI := y.point.toAlgebra
  let m := Extension.Cotangent.map (y.morphism S g h) (Extension.Cotangent.mk x)
  change L.line (y.scalar.symm m) = _
  have eq : includeCoeff L.square_extension (y.scalar (y.scalar.symm m)) =
      L.line (y.scalar.symm m) := L.include_put _
  rw [← eq,LinearEquiv.apply_symm_apply]
  exact residual_mk L.square_extension (y.morphism S g h) x

end Based

end SHIGURE.Mixed
