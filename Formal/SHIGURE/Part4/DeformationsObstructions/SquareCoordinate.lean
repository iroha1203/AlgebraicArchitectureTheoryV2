import Formal.SHIGURE.Part4.DeformationsObstructions.SquareSlots
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffLow

/-! # Explicit residues in the generated cochain groups -/

noncomputable section
namespace SHIGURE.Rotation.Square
open Graph Cech

open CategoryTheory Opposite
variable (m : ℕ) [NeZero m]

/-- Equation coefficients before comparing the two classes. -/
abbrev coeff (m : ℕ) := (equations m U).coeff

/-- Read a quotient class by reducing its integer representative at a vertex. -/
def coord {A : Region U} (v : Point A.val) : sections (coeff m) A ≃+ ZMod m :=
  ((residues m U (op A)).trans (scalarAt v)).toAddEquiv

/-- Insert a scalar into a region, returning zero if no vertex is present. -/
def put (A : Region U) (x : ZMod m) : sections (coeff m) A :=
  (residues m U (op A)).symm (write A.val x)

/-- Every retained vertex reads the same scalar. -/
theorem coord_put {A : Region U} (v : Point A.val) (x : ZMod m) :
    coord m (A := A) v (put m A x) = x := by
  change scalarAt v (residues m U (op A) ((residues m U (op A)).symm _)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- Restriction does not change the scalar when there is a vertex to read. -/
theorem coord_res {A B : Region U} (h : A ≤ B) (v : Point A.val) (w : Point B.val)
    (x : sections (coeff m) B) :
    coord m (A := A) v (res (coeff m) h x) = coord m (A := B) w x :=
  residues_constant m U (homOfLE h).op x v w

/-- Every class on an empty region is zero. -/
theorem eq_empty {A : Region U} (h : A.val = ∅) : Subsingleton (sections (coeff m) A) :=
  empty_ring m U (op A) h

end SHIGURE.Rotation.Square
