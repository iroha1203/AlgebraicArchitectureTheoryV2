import Formal.SHIGURE.Part3.SemanticChanges.GenuineProgramDenotations
import Formal.SHIGURE.Part3.SemanticChanges.FixedRelationRepresentativeExample

/-!
# Examples for positive program denotations

The duplicated unary atom retains its native empty interpretation. Reading
that conjunction as the full relation violates its formation rule.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges

namespace GenuineProgramExample

open FixedRelationRepresentativeExample

/-- A nonempty carrier carrying the empty unary relation. -/
def emptyUnary : Structure signature where
  carrier _ := Unit
  total n := nomatch n
  relation _ := ∅
  partialDomain n := nomatch n
  partialValue n := nomatch n
  quantity n := nomatch n

/-- The chosen representative is accepted with its original positive meaning. -/
theorem duplicate_native :
    ProgramPredicateDenotes (nativePredicateFiber emptyUnary) (duplicate.translation.relation ())
      {x | (duplicate.translation.relation ()).Holds emptyUnary x} :=
  nativePredicateDenotes _ _

/-- Keeping the correct primitive atom and evaluating its conjunction as
the full singleton relation violates the conjunction formation rule. -/
theorem duplicate_not_full :
    ¬ ProgramPredicateDenotes (nativePredicateFiber emptyUnary) (duplicate.translation.relation ())
      (Set.univ : Set (Assignment emptyUnary.carrier [()])) := by
  intro d
  let x : Assignment emptyUnary.carrier [()] := .cons () .empty
  have h := duplicateAtom_le (nativePredicateFiber emptyUnary) _ d
  exact h (show x ∈ (Set.univ : Set (Assignment emptyUnary.carrier [()])) from Set.mem_univ _)

end GenuineProgramExample

end SHIGURE.SemanticChanges
