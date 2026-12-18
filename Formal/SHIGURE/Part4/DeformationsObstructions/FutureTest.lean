import Formal.SHIGURE.Part4.DeformationsObstructions.FutureCoker
import Formal.SHIGURE.Part4.DeformationsObstructions.FuturePublic
import Formal.SHIGURE.Part4.DeformationsObstructions.FutureOrder
import Mathlib.Algebra.Field.ZMod

/-! # Both tests in characteristic two -/

noncomputable section
namespace SHIGURE.Future
universe u v w t r z
open Jet Request

namespace Test

/-- Two executions return the original public value, while only one
private state admits the new demand. -/
theorem contrast (q : ZMod 2) :
    (publicRun (q,pair 1 0) [(),()]).1 = q ∧
    (publicRun (q,pair 0 0) [(),()]).1 = q ∧
    Nonempty (Solutions (law (ZMod 2)) 0 (pair 1 0) 1) ∧
    ¬ Nonempty (Solutions (law (ZMod 2)) 0 (pair 0 0) 1) := by
  refine ⟨?_,?_,lifted _,blocked _⟩ <;>
    simp [publicRun_eq,show (2 : ZMod 2) = 0 by decide]

/-- The second test is positive, the third negative, even in characteristic two. -/
theorem orders :
    (∃ y : RingAt (ZMod 2) 3, reduce _ y = eps _ 2 ∧ y ^ 3 = 0) ∧
    ¬ ∃ x : RingAt (ZMod 2) 4, reduce _ (lower _ x) = eps _ 2 ∧ x ^ 3 = 0 :=
  ⟨(second _).1,impossible _⟩

end Test

end SHIGURE.Future
