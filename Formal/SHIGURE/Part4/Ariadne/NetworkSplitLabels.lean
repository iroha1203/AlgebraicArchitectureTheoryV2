import Formal.SHIGURE.Part4.Ariadne.NetworkSplitData

/-! # The two actual segment labels in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

open Subdivision CategoryTheory
variable (x y : F) (S : Set design.Candidate)
local notation "R" => ops true x y
local notation "mid" => midLabel R R repeated firstOp secondOp (factors x y)

/-- The actual first correction, as a field element. -/
def alpha (q : Expanded x y S) : F := mid (q.coord (first repeated))

/-- The actual second correction, as a field element. -/
def beta (q : Expanded x y S) : F := label R R p (q.coord (second repeated))

/-- Contract both occurrences of a by exactly the same formula. -/
theorem contraction (q : Expanded x y S) :
    (answers true x y S (contract x y S q).1).val.2.1 = beta x y S q - alpha x y S q := by
  let P := (division x y).pairForward design eligible S (diagram true x y)
  have eq := ((division x y).pairForward_coord design eligible S (diagram true x y) q).1
  change label R R p ((P.obj q).1.coord repeated) = _
  rw [show (P.obj q).1.coord = _ from eq, Factor.collapse_pair]
  have h := right_label R R repeated firstOp secondOp (factors x y) (q.coord (first repeated))
  rw [map_add, sub_eq_add_neg]
  exact congrArg (label R R p (q.coord (second repeated)) + ·) h

/-- Any requested first label gives precisely the two coordinates
(r,h+r) for the inverse comparison. -/
theorem expansion (q : Repairs true x y S) (r : F) :
    let z := (contract x y S).symm (q,r)
    (alpha x y S z, beta x y S z) = (r, (answers true x y S q).val.2.1 + r) := by
  intro z
  have eq : contract x y S z = (q,r) := (contract x y S).apply_symm_apply _
  have a : alpha x y S z = r := congrArg Prod.snd eq
  have b := contraction x y S z
  rw [eq,a] at b
  exact Prod.ext a (sub_eq_iff_eq_add.mp b.symm)

end SHIGURE.Ariadne.Network
