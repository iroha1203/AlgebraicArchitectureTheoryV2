import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalConormal

/-! # The dual coordinates on the conormal module -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial Algebra SquareZero

/-- The scalar structure of the chosen presentation is the quotient map. -/
theorem scalar (p : G.toExtension.Ring) :
    algebraMap G.toExtension.Ring A p = Ideal.Quotient.mk I p := by
  refine (G.algebraMap_apply p).trans ?_
  have e : aeval (R := S) G.val = Ideal.Quotient.mkₐ S I := by
    apply MvPolynomial.algHom_ext
    intro n
    rw [aeval_X]
    rfl
  exact DFunLike.congr_fun e p

/-- The first coefficient is linear in the class, including the action of A. -/
def extract (i : ℕ) : G.toExtension.Cotangent →ₗ[A] A where
  toFun := coordinate i
  map_add' x y := by
    obtain ⟨x,rfl⟩ := Extension.Cotangent.mk_surjective x
    obtain ⟨y,rfl⟩ := Extension.Cotangent.mk_surjective y
    rw [← map_add,coordinate_mk,coordinate_mk,coordinate_mk]
    exact map_add (linear i) _ _
  map_smul' r x := by
    obtain ⟨x,rfl⟩ := Extension.Cotangent.mk_surjective x
    obtain ⟨p,rfl⟩ := G.toExtension.algebraMap_surjective r
    rw [algebraMap_smul,← map_smul,coordinate_mk,coordinate_mk]
    have hx : x.val ∈ I := (show G.toExtension.ker = I from quotientGenerators_ker I).le x.property
    rw [RingHom.id_apply,scalar]
    exact linear_smul i p x.val hx

/-- Each component distinguishes its own generator from all others. -/
theorem extract_class (i j : ℕ) : extract i (classAt j) = if j = i then 1 else 0 := by
  change coordinate i (Extension.Cotangent.mk (relationAt j)) = _
  rw [coordinate_mk]
  have h := linear_mul i j 1
  rw [one_mul,map_one] at h
  exact h

end SHIGURE.Universal
