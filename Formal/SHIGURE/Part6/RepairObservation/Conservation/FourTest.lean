import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourCochains

/-! # Computing the differential of the reflected six-loop network

## Implementation notes

Evaluate both relative face coordinates on the original cochain.
The two occurrences of the reflected edge cancel in degree one.
The formulas therefore apply at every input and every scope.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Four
open Quiver AffineTower Network
variable (x y : F)
local notation "T" => ops true x y
local notation "𝓡" => selection T T
local notation "lin" => scalar T T

/-- The two coordinates in the face group, in the order of the two words. -/
def pair : (Bool → F) ≃ₗ[F] F × F where
  __ := Equiv.boolArrowEquivProd F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual relative face group of Example 11.14. -/
abbrev Faces := Space.G2 F design.P 𝓡

/-- Read the two face labels in their original target kernels. -/
def faceMap : Faces x y →ₗ[F] F × F :=
  pair.toLinearMap.comp ((arrays T T cells.tgt).toLinearMap.comp
    (Space.G2 F design.P 𝓡).subtype)

/-- There are no other relative face coordinates. -/
theorem faceMap_injective : Function.Injective (faceMap x y) := by
  intro a b e
  exact Subtype.ext ((arrays T T cells.tgt).injective (pair.injective e))

/-- The two rows of the displayed differential, with coordinate order e,a,b,c. -/
def matrix (q : Quad) := (q.1 + q.2.2.1, q.1 - q.2.2.1 + q.2.2.2)

variable (S : Set design.Candidate)

/-- The matrix computes the actual relative differential for every scope. -/
theorem differential (h : Cochains x y S) :
    faceMap x y (Freeze.edgeD design F lin S h) = matrix (read x y S h) := by
  have e : edgeTest (tables true x y) cells (labels x y S h) =
      arrays T T cells.tgt ((𝓡).d1 cells h.val) := edge_labels T T cells h.val
  change pair (arrays T T cells.tgt ((𝓡).d1 cells h.val)) = _
  rw [← e, ← restore]
  exact Prod.ext (first_d true x y _ _ _ _) (second_d true x y _ _ _ _)

/-- The cycle condition, evaluated in those same face coordinates. -/
theorem closed_iff (h : Cochains x y S) :
    design.d1 𝓡 S h = 0 ↔ matrix (read x y S h) = 0 := by
  rw [← differential, map_eq_zero_iff _ (faceMap_injective x y)]
  rfl

/-- At a zero right side these are exactly the tuple tests of Example 11.14. -/
theorem pass_zero_iff (q : Quad) :
    Pass true 0 0 S q ↔
      (b ∉ S → q.2.2.1 = 0) ∧ (c ∉ S → q.2.2.2 = 0) ∧ matrix q = 0 := by
  rcases q with ⟨u,h,z,v⟩
  simp only [Pass, matrix, if_true, Prod.mk_eq_zero]

end SHIGURE.Ariadne.Conservation.Four
