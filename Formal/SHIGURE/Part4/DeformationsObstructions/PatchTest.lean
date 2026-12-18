import Formal.SHIGURE.Part4.DeformationsObstructions.PatchPoint

/-! # A regular and a singular presentation in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix

namespace Test
variable (B : Type u) [CommRing B]

/-- A single dependent coordinate and no free coordinates. -/
abbrev index : (Fin 1 ⊕ Empty) ≃ Fin 1 := Equiv.sumEmpty _ _

/-- The identity equation admits the expected chart point. -/
theorem identity :
    ∃ f : Chart (fun _ => (X 0 : MvPolynomial (Fin 1) B)) index →ₐ[B] B,
      values _ index f = 0 := by
  let F : Fin 1 → MvPolynomial (Fin 1) B := fun _ => X 0
  have h (i) : aeval (0 : Fin 1 → B) (F i) = 0 := aeval_X _ _
  have hu : IsUnit (minor F index (0 : Fin 1 → B)) := by
    rw [minor,Matrix.det_fin_one,Matrix.submatrix_apply,full_apply]
    change IsUnit (aeval (0 : Fin 1 → B) (pderiv 0 (X 0 : MvPolynomial (Fin 1) B)))
    rw [pderiv_X_self,map_one]
    exact isUnit_one
  exact ⟨_,values_point F index _ h hu⟩

/-- For the zero equation the chart is empty over a nontrivial ring. -/
theorem singular [Nontrivial B] : IsEmpty (Chart (fun _ => (0 : MvPolynomial (Fin 1) B))
    index →ₐ[B] B) := by
  constructor
  intro f
  have h := regular _ index f
  rw [minor,Matrix.det_fin_one,Matrix.submatrix_apply,full_apply,map_zero,map_zero] at h
  exact not_isUnit_zero h

end Test

end SHIGURE.SmoothPatch
