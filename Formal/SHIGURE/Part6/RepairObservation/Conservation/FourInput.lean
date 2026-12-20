import Formal.SHIGURE.Part6.RepairObservation.Conservation.FourTest

/-! # The promised input of Example 21.18 in the actual two coordinates

## Implementation notes

Use the image of the full differential as the domain. It reaches both
face coordinates independently by varying the always allowed edge e
and the candidate c. Negation reads the supplied translations x,y
from the signed defect, consistently with (21.1).
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Four
open Quiver AffineTower Network
variable (x y : F)
local notation "T" => ops true x y
local notation "𝓡" => selection T T
local notation "lin" => scalar T T

/-- The input space promised in Theorem 21.17. -/
abbrev Input := (Freeze.edgeD design F lin Set.univ).range

/-- Full permission realizes all pairs of labels. -/
theorem realize_pair (a b : F) :
    ∃ h : Cochains x y Set.univ,
      faceMap x y (Freeze.edgeD design F lin Set.univ h) = (a,b) := by
  obtain ⟨h, he⟩ := (full x y).surjective (a,0,0,b-a)
  rw [full_apply] at he
  refine ⟨h, ?_⟩
  rw [differential, he]
  exact Prod.ext (add_zero a) (by change a - 0 + (b - a) = b; rw [sub_zero, add_comm, sub_add_cancel])

/-- In this example the promised range already contains the entire face space. -/
theorem full_image : Function.Surjective (Freeze.edgeD design F lin Set.univ) := by
  intro d
  obtain ⟨h, he⟩ := realize_pair x y (faceMap x y d).1 (faceMap x y d).2
  exact ⟨h, faceMap_injective x y he⟩

/-- Linear identification of every promised defect with a pair of independent inputs. -/
def inputs : Input x y ≃ₗ[F] F × F :=
  LinearEquiv.ofBijective (-(faceMap x y).comp (Input x y).subtype) (by
    constructor
    · intro a b e
      exact Subtype.ext (faceMap_injective x y (neg_injective e))
    · rintro ⟨a,b⟩
      obtain ⟨h, he⟩ := realize_pair x y (-a) (-b)
      refine ⟨(Freeze.edgeD design F lin Set.univ).rangeRestrict h, ?_⟩
      change -faceMap x y (Freeze.edgeD design F lin Set.univ h) = (a,b)
      rw [he]
      exact neg_neg (a,b))

/-- These are the two coordinates of the right hand side of the correction equation. -/
theorem inputs_apply (d : Input x y) : inputs x y d = -faceMap x y d.val := rfl

/-- The raw comparison defect of the original input belongs to this space. -/
def actual : Input x y :=
  ⟨design.P.defect (diagram true x y) (law true x y), full_image x y _⟩

/-- On the raw defect the chart returns exactly the two supplied input translations. -/
theorem inputs_actual : inputs x y (actual x y) = (x,y) := by
  have h : faceDefect (tables true x y) cells (fun _ => 0) =
      arrays T T cells.tgt (diagram true x y).delta :=
    funext (faceDefect_table T T cells (fun _ => 0) (aligned true x y))
  change -pair (arrays T T cells.tgt (diagram true x y).delta) = _
  rw [← h]
  have e : pair (faceDefect (tables true x y) cells (fun _ => 0)) = -(x,y) :=
    Prod.ext (defect true x y).1 (defect true x y).2
  rw [e, neg_neg]

end SHIGURE.Ariadne.Conservation.Four
