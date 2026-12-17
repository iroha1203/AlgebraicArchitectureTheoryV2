import Formal.SHIGURE.Part4.Ariadne.PathSeamGroup
import Formal.SHIGURE.Part4.Ariadne.PathSeamRigid

/-! # The two actual restriction functors in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory

/-- Both inclusions into the sides retain exactly the shared vertex. -/
def inclusion (i : Bool) : overlap.Sub (part i) := by
  cases i
  · exact (part false).inter_left (part true)
  · exact (part false).inter_right (part true)

/-- The horizontal legs of the comparison diagram are the actual restrictions
of permitted local repairs and their reidentifications. -/
def leg (i : Bool) : Frozen (part i) ⥤ Shared :=
  ObjectProperty.ι (frozenAt (part i)) ⋙ Patch.restrict diagram ends (inclusion i)

/-- No arrow from either side can change the label on the overlap. -/
theorem leg_zero (i : Bool) {a b : Frozen (part i)} (f : a ⟶ b) :
    seamHom ((leg i).obj a) ((leg i).obj b) ((leg i).map f) = 0 := by
  obtain rfl := frozen_eq a b
  letI := sideUnique i a a
  have h : f = 𝟙 a := Subsingleton.elim _ _
  rw [h, (leg i).map_id, seam_id]

/-- The nonidentity translation by one cannot be extended over either side. -/
theorem no_extension (i : Bool) (a : Frozen (part i)) :
    ¬ ∃ f : a ⟶ a, (leg i).map f = freeArrow ((leg i).obj a) ((leg i).obj a) 1 := by
  rintro ⟨f,h⟩
  have e := leg_zero i f
  rw [h] at e
  exact one_ne_zero (((seamHom _ _).apply_symm_apply 1).symm.trans e)

end SHIGURE.Ariadne.TwoStep
