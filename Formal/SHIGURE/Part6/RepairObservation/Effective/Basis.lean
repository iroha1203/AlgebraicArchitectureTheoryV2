import Formal.SHIGURE.Part6.RepairObservation.Effective.Known
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.LatticeBasis

/-! # Coordinates of the two field bases

Proposition 21.9, kernel and image bases.

## Implementation notes

The actual coefficient tables come from the existing reduction. The
basis statements of Lemma 19.6 certify their columns in the submodules
of the given input and output spaces. No abstract basis is used as an
input to any solver.
-/

namespace SHIGURE.Correction.Effective

open Matrix Module Smith
universe r
variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
variable (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
variable (L : Mat K l n) (s : Fin l → K)

/-- The computed T is a basis matrix of the kernel of the known rows. -/
theorem known_basis {P} (h : known D B b L s = some P) :
    ∃ e : Basis (Fin (n - (fieldForm L).diag.rank)) K (LinearMap.ker L.mulVecLin),
      ∀ i j, (e j).val i = P.T i j := by
  rw [(known_coordinates D B b L s h).2]
  exact basis_of_columns _ _ (fieldForm L).kernelMatrix_injective (fieldForm L).kernelMatrix_iff

/-- The correction image matrix computes an actual basis in the original coordinates. -/
theorem image_basis :
    ∃ e : Basis (Fin (fieldForm D).diag.rank) K (LinearMap.range D.mulVecLin),
      ∀ i j, (e j).val i = (fieldForm D).imageMatrix i j :=
  (fieldForm D).image_basis

end SHIGURE.Correction.Effective
