import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffData
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffSigns

/-! # The differential squares to zero in every ordered Čech degree -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} (M : Coeff.{u,v,w} U) {n : ℕ}

/-- Restriction of the inner sum is the sum of the composite restrictions. -/
theorem expand (x : Cochains M n) (s : Simplex I (n+2)) (i : Fin (n+3)) :
    component M s i (delta M n x) =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val •
        atFace M x (face (face s i) j) ((face_le U s i).trans (face_le U _ j)) := by
  change res M (face_le U s i) (delta M n x (face s i)) = _
  rw [delta_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact congrArg ((-1 : ℤ)^j.val • ·)
    (res_res M (face_le U s i) (face_le U (face s i) j) _)

/-- The ordered Čech differential squares to zero by pairwise cancellation. -/
theorem twice (x : Cochains M n) : delta M (n+1) (delta M n x) = 0 := by
  funext s
  rw [delta_apply]
  simp_rw [expand, Finset.smul_sum]
  exact cancel_faces (fun i j => atFace M x (face (face s i) j)
    ((face_le U s i).trans (face_le U _ j)))
    fun i j => atFace_eq M x _ _ (face_face s i j)

end SHIGURE.Cech
