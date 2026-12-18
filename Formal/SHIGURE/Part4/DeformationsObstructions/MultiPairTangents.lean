import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairExample

/-! # The two independent tangents in the failed pair of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Test.PairPoint
open MvPolynomial Algebra
variable (k : Type) [CommRing k]

/-- Vanishing in the first-order quotient forces both linear coefficients
to vanish on every relation of the presentation. -/
theorem directions :
    ![(1 : k),0] ∈ Tangent (coords k) ∧ ![(0 : k),1] ∈ Tangent (coords k) := by
  rw [tangent_iff,tangent_iff]
  have eqn : (pairTop k).project.comp (aeval (two k)) = aeval (coords k).val := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,coord]
  have e : two k = pairAt (center (coords k)) ![1,0] ![0,1] 0 := by
    rw [at_origin]
    funext i
    revert i
    exact Fin.forall_fin_two.mpr ⟨rfl,rfl⟩
  have test (x : (coords k).toExtension.ker) :=
    (DFunLike.congr_fun eqn x.val).trans ((coords k).aeval_val_eq_zero x.property)

  have z : (0 : First k) = (pairTop k).project (pack₂ 0 0 0 0) :=
    (map_zero (pairTop k).project).symm
  constructor
  · intro x
    have hx : (pairTop k).project (aeval (two k) (x.val : MvPolynomial (Fin 2) k)) =
        (pairTop k).project (pack₂ 0 0 0 0) := (test x).trans z
    rw [e,read_pair,lower_pair] at hx
    exact hx.2.1
  · intro x
    have hx : (pairTop k).project (aeval (two k) (x.val : MvPolynomial (Fin 2) k)) =
        (pairTop k).project (pack₂ 0 0 0 0) := (test x).trans z
    rw [e,read_pair,lower_pair] at hx
    exact hx.2.2

end Test.PairPoint

end SHIGURE.Mixed
