import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryGlobal

/-! # A missing domain answer versus a negative domain answer in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
namespace Test

/-- One ordinary and one partial unary operation. -/
def sig : Signature where
  SortType := Unit
  Total := Unit
  Partial := Unit
  Rel := Empty
  Quantity := Empty
  totalArity _ := ⟨[()],()⟩
  partialArity _ := ⟨[()],()⟩
  relInputs := Empty.elim
  quantityArity := Empty.elim

/-- Keep the ordinary operation fixed and change only the domain. -/
def model (b : Bool) : Structure sig where
  carrier _ := Bool
  total _ xs := !xs.head
  relation := fun r => Empty.elim r
  partialDomain _ := {xs | xs.head = b}
  partialValue _ x := x.val.head
  quantity := fun q => Empty.elim q

/-- The input on which the two domains differ. -/
def probe : Input (sig := sig) (model true).carrier :=
  .partialOp () (.cons true .empty)

/-- The models agree on every ordinary query. The answer for the
partial input distinguishes a defined value from an absent one. -/
theorem contrast :
    (∀ xs, read (model true) (.total () xs) = read (model false) (.total () xs)) ∧
    read (model true) probe = (Part.some true : Part Bool) ∧
    read (model false) probe = (Part.none : Part Bool) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · apply Part.ext
    intro x
    exact ⟨fun ⟨_,h⟩ => Part.mem_some_iff.mpr h.symm, fun h =>
      ⟨rfl,(Part.mem_some_iff.mp h).symm⟩⟩
  · apply Part.ext
    intro x
    exact ⟨fun ⟨h,_⟩ => False.elim (Bool.false_ne_true (Eq.symm h)), fun ⟨h,_⟩ => False.elim h⟩

end Test

end SHIGURE.Queries
