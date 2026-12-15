import Formal.SHIGURE.Part4.HomologicalFoundations.SquareKernel

/-!
# Arbitrary corrections of the ambient lift in Theorem 12.2

Implementation notes. The basis of differentials identifies a correction
with a family indexed by the variables, without a support condition.
Only the differential of an individual relation needs finite support.
-/

noncomputable section
namespace SHIGURE.SquareZero
open Algebra Algebra.Extension MvPolynomial
universe u
variable {k R A ι : Type u} [CommRing k] [CommRing A] [CommRing R]
  [Algebra k R] [Algebra k A] [Algebra A R] [IsScalarTower k A R]
  {E : Extension.{u} k R} (h : E.ker ^ 2 = ⊥) (S : Generators k A ι)
  (f : S.toExtension.Hom E)

/-- Apply an arbitrary correction to each variable in (12.2). -/
def correct (u : ι → E.Cotangent) : S.toExtension.Hom E := by
  let v := fun i => f.toAlgHom (X i) + includeCoeff h (u i)
  refine ⟨(aeval (R := k) v).toRingHom, fun a => (aeval (R := k) v).commutes a, ?_⟩
  intro x
  suffices (IsScalarTower.toAlgHom k E.Ring R).comp (aeval v) =
      (IsScalarTower.toAlgHom k A R).comp (IsScalarTower.toAlgHom k S.Ring A) from
    DFunLike.congr_fun this x
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, aeval_X, v,
    map_add, reduce_coeff, add_zero, Hom.toAlgHom_apply, Hom.algebraMap_toRingHom]
  rfl

/-- Evaluation of the corrected map on the generators of the presentation. -/
theorem correct_X (u : ι → E.Cotangent) (i : ι) :
    (correct h S f u).toAlgHom (X i) = f.toAlgHom (X i) + includeCoeff h (u i) :=
  aeval_X (R := k) (fun j => f.toAlgHom (X j) + includeCoeff h (u j)) i

/-- The difference of lifts records precisely the chosen coordinates. -/
theorem correct_sub_basis (u : ι → E.Cotangent) (i : ι) :
    (correct h S f u).sub f (S.cotangentSpaceBasis i) = u i := by
  rw [S.cotangentSpaceBasis_apply]
  apply includeCoeff_injective h
  erw [Hom.sub_one_tmul, includeCoeff_mk]
  change (correct h S f u).toAlgHom (X i) - f.toAlgHom (X i) = _
  rw [correct_X, add_sub_cancel_left]

/-- Every linear correction is realized by an actual ambient lift. -/
theorem correct_sub (t : S.toExtension.CotangentSpace →ₗ[A] E.Cotangent) :
    (correct h S f (fun i => t (S.cotangentSpaceBasis i))).sub f = t := by
  apply S.cotangentSpaceBasis.ext
  exact correct_sub_basis h S f _

/-- Formula (12.2). The support is taken after evaluation in A. -/
theorem correct_residual (u : ι → E.Cotangent) (x : S.toExtension.ker) :
    Cotangent.map (correct h S f u) (Cotangent.mk x) =
      Cotangent.map f (Cotangent.mk x) +
        ∑ i ∈ (S.cotangentSpaceBasis.repr (S.toExtension.cotangentComplex
          (Cotangent.mk x))).support, (aeval S.val (pderiv i x.val)) • u i := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← LinearMap.sub_apply, Cotangent.map_sub_map,
    LinearMap.comp_apply]
  let y := S.toExtension.cotangentComplex (Cotangent.mk x)
  let g := (correct h S f u).sub f
  calc
    g y = g (∑ i ∈ (S.cotangentSpaceBasis.repr y).support,
        S.cotangentSpaceBasis.repr y i • S.cotangentSpaceBasis i) := by
      exact congrArg g (S.cotangentSpaceBasis.linearCombination_repr y).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, correct_sub_basis h S f u i]
      exact congrArg (· • u i) (S.cotangentSpaceBasis_repr_one_tmul x.val i)

end SHIGURE.SquareZero
