import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverData

/-! # Face inclusions in the ordered Čech complex of Theorems 12.5 and 12.6 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)

variable {n : ℕ}

/-- Delete the entry in position i. -/
def face (s : Simplex I (n+1)) (i : Fin (n+2)) : Simplex I n :=
  i.succAboveOrderEmb.trans s

/-- Intersecting with one more member gives the inclusion used for restriction. -/
theorem face_le (s : Simplex I (n+1)) (i : Fin (n+2)) :
    overlap U s ≤ overlap U (face s i) :=
  fun _ h k => h (i.succAbove k)

/-- Deleting two different positions in either order gives the same tuple. -/
theorem face_face (s : Simplex I (n+2)) (i : Fin (n+3)) (j : Fin (n+2)) :
    face (face s (i.succAbove j)) (j.predAbove i) = face (face s i) j := by
  ext k
  exact congrArg s (Fin.succAbove_succAbove_succAbove_predAbove i j k)

end SHIGURE.Cech
