import Formal.SHIGURE.Part4.Ariadne.LoopDivideRead

/-! # Complete recovery from the old reflection shift in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open Subdivision
variable (S : Set design.Candidate)

/-- The old correction is the difference of the segment corrections. -/
theorem contraction (h : b ∈ S) (a : Expanded S) :
    answers S h (contract S a).1 = (triple a.coord).2.1 - (triple a.coord).1 := by
  have e := (division.pairForward_coord design eligible S diagram a).1
  change label ops ops p (((division.pairForward design eligible S diagram).obj a).1.coord
    repeated) = _
  rw [e]
  exact collapse_a a.coord

/-- The inverse comparison with prescribed first shift restores (r,h+r,1). -/
theorem expansion (h : b ∈ S) (a : Repairs S) (r : F) :
    let q := (contract S).symm (a,r)
    triple q.coord = (r,answers S h a + r,1) := by
  intro q
  have eq : contract S q = (a,r) := (contract S).apply_symm_apply _
  have hu : (triple q.coord).1 = r := congrArg Prod.snd eq
  have hv := contraction S h q
  rw [eq, hu] at hv
  have hz := collapse_b q.coord
  have e := (division.pairForward_coord design eligible S diagram q).1
  have ha : (contract S q).1.coord = division.collapse q.coord := e
  rw [← ha, eq] at hz
  let z := repairRows ops ops cells (fun _ => -1) aligned design S a
  exact Prod.ext hu (Prod.ext (sub_eq_iff_eq_add.mp hv.symm)
    (hz.symm.trans ((face_iff z.val).mp z.property.2.2)))

end SHIGURE.Ariadne.DoubleLoop
