import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueActions
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueSorts
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationExamples

/-! # Empty observation sorts

## Implementation notes

Keep the precise comparison groupoid of the sort exchange in Theorem
23.2, and put the empty set on both of its sorts. Both sorts are now
prescribed. No tagged element can witness a violation, so the entire
finite catalogue has to be checked at the type level.
-/

namespace SHIGURE.FiniteDetermination.Search.EmptyObservations

open CategoryTheory Observation Labeling Examples.SortSwap

/-- The unique list on an empty set of symbols or states. -/
private def empty : Enumeration Empty := ⟨[], fun x => nomatch x⟩

/-- Both declared observation sorts are empty. -/
def inventory : Inventory theory where
  frame := ⟨fun _ => Empty, Set.univ, Empty, fun _ => Empty⟩
  data := {
    carrier := fun _ => empty
    carrierEq := fun _ => inferInstanceAs (DecidableEq Empty)
    total := empty
    totalEq := inferInstanceAs (DecidableEq Empty)
    relation := empty
    relationEq := inferInstanceAs (DecidableEq Empty)
    partialOp := empty
    partialOpEq := inferInstanceAs (DecidableEq Empty)
    quantity := empty
    quantityEq := inferInstanceAs (DecidableEq Empty)
    slot := empty
    slotEq := inferInstanceAs (DecidableEq Empty)
    value := fun x => nomatch x }
  sorts := input.sorts
  sortEq := input.sortEq
  laws := input.laws

/-- The underlying words are unchanged. -/
def system : Labeling.{0} Name := { labels with input := fun _ => inventory }

/-- No value can belong to either sort. -/
def names : ValueNames system where
  Name := Empty
  equal := inferInstance
  name _ x := nomatch x.2
  defined _ x := nomatch x.2
  unique _ _ _ c := nomatch c

/-- The actual two-sort model. -/
def point : system.Node :=
  ⟨.star,
    { total := fun f => nomatch f
      relation := fun r => nomatch r
      partialOp := fun p => nomatch p
      quantity := fun q => nomatch q
      slot := fun s => nomatch s },fun n => nomatch n⟩

/-- The permutation passes the full ambient comparison test. -/
def exchange : Node.Arrow point point :=
  ⟨true, (fun _ x => x, fun _ x => x),
    ((system.isoScan (i := .star) (j := .star) true point.value point.value).correct _).mp rfl⟩

/-- The value test is vacuous. The type test accepts the identity,
rejects the exchange and rules out this unrestricted catalogue. -/
theorem empty_test :
    names.Preserves exchange ∧
      FixedSorts.test (L := system) inventory.sorts (fun _ => id)
        .star .star (perm false) = true ∧
      FixedSorts.test (L := system) inventory.sorts (fun _ => id)
        .star .star (perm true) = false ∧
      FixedSorts.catalogue (L := system) inventory.sorts (fun _ => id) catalogue = false :=
  ⟨(names.check_iff exchange).mp rfl,rfl,rfl,rfl⟩

end SHIGURE.FiniteDetermination.Search.EmptyObservations
