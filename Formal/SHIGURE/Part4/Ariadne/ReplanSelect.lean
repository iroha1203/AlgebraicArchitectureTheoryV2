import Formal.SHIGURE.Part4.Ariadne.PartitionMask

/-! # One effective support projection in Theorem 11.7 -/

namespace SHIGURE.Ariadne.Replan
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (U : Closed K)
open Partition
variable (zero : ∀ x, R.A x) (hz : ∀ x, zero x = 0)
  (W : Set (Edge V)) [DecidablePred (· ∈ W)]

include hz in
/-- Step 5. The finite support decision and supplied zero values
implement the mathematical mask at every original name. -/
theorem mask_apply (a : Space.C1 k L.P U R) (d : U.edges) :
    (if d.val ∈ W then a.val d else zero d.val.2.1) = (mask k L U R W a).val.val d := by
  by_cases h : d.val ∈ W
  · rw [if_pos h, mask_mem k L U R W a d h]
  · rw [if_neg h, mask_out k L U R W a d h, hz]

/-- Theorem 11.7, step 5. Select one support in the original
relative cochain. Only the decision and the supplied zero are
needed at run time. -/
def select (hz : ∀ x, zero x = 0) (a : Space.C1 k L.P U R) : supported k L U R W := by
  let v := fun d : U.edges => if d.val ∈ W then a.val d else zero d.val.2.1
  have hv : v = (mask k L U R W a).val.val := funext (mask_apply U zero hz W a)
  have h : v ∈ Space.C1 k L.P U R := hv.symm ▸ (mask k L U R W a).val.property
  refine ⟨⟨v, h⟩, fun d hd => ?_⟩
  exact (congrFun hv d).trans ((mask k L U R W a).property d hd)

/-- Step 5. Both projections agree as elements of the corresponding
submodules, so their values can be passed to the block equations. -/
theorem select_eq (a : Space.C1 k L.P U R) :
    select U zero W hz a = mask k L U R W a :=
  Subtype.ext (Subtype.ext (funext (mask_apply U zero hz W a)))

end SHIGURE.Ariadne.Replan
