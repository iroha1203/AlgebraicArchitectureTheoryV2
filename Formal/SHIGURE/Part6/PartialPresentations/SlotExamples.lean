import Formal.SHIGURE.Part6.PartialPresentations.SlotSearch
import Formal.SHIGURE.Part6.PartialPresentations.SlotTable
import Formal.SHIGURE.Part6.PartialPresentations.CoreExample

/-! # Finding a minimum and detecting impossibility on one table

## Implementation notes

Keep only the background of Example 18.2. The output can read either the
unconstrained slot or the operation table. The same two values are possible
in both cases, but only the first output can be recovered by observation.
The search proofs work independently of the order of the enumerations.
-/

namespace SHIGURE.Observation.CoreExample
open LawExample

/-- Vary the table and the slot independently. -/
def freePoint (x y : Fin 2) : ↥(family.select ∅).Comp :=
  ⟨{constant x with slot := fun _ => y}, by rw [Family.select_empty]; rfl⟩

/-- Choose what to read on this fiber. -/
def readOutput (useSlot : Bool) (w : ↥(family.select ∅).Comp) : Fin 2 :=
  if useSlot then w.val.slot () else w.val.total () zero

/-- Supply the background equality to the finite table test. -/
def testOutput (useSlot : Bool) (J : Finset frame.Slot) :
    Decidable (Sufficient (readOutput useSlot) (J : Set frame.Slot)) :=
  family.decideSufficient ∅ finiteData (fun w => decEq (w.quantity () .empty) 0)
    (readOutput useSlot) J

/-- Search the finite table using the test of Theorem 18.12. -/
def searchOutput (useSlot : Bool) : Option (Finset frame.Slot) :=
  minimumSlots finiteData.slot (readOutput useSlot) (testOutput useSlot)

/-- The one available slot gives exactly the minimum for its own reading. -/
theorem minimum_singleton : searchOutput true = some {()} := by
  have hs : Sufficient (readOutput true) Set.univ :=
    (sufficient_iff _ _).mpr fun _ _ h => h () trivial
  unfold searchOutput
  cases h : minimumSlots finiteData.slot (readOutput true) (testOutput true) with
  | none =>
    exact ((empty_mem_differences_iff_not_sufficient_univ _).mp
      ((minimumSlots_none_iff finiteData.slot (readOutput true) (testOutput true)).mp h) hs).elim
  | some J =>
    have hj := (minimumSlots_some finiteData.slot (readOutput true) (testOutput true) h).1.1
    have hm : () ∈ J := by
      by_contra hn
      apply (by decide : (0 : Fin 2) ≠ 1)
      exact (sufficient_iff _ _).mp hj (freePoint 0 0) (freePoint 0 1)
        (fun i hi => by cases i; exact (hn hi).elim)
    congr 1
    ext i
    cases i
    exact iff_of_true hm (Finset.mem_singleton_self _)

/-- An empty disagreement edge invalidates even full observation. -/
theorem no_solution : searchOutput false = none := by
  apply (minimumSlots_none_iff finiteData.slot (readOutput false) (testOutput false)).mpr
  apply (empty_mem_differences_iff_not_sufficient_univ _).mpr
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1)
    ((sufficient_iff _ _).mp h (freePoint 0 0) (freePoint 1 0) (fun _ _ => rfl))

end SHIGURE.Observation.CoreExample
