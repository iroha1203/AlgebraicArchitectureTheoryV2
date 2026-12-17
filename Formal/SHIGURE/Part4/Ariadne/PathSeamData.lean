import Formal.SHIGURE.Part4.Ariadne.PathScopeCover
import Formal.SHIGURE.Part4.Ariadne.PathScopePairs
import Formal.SHIGURE.Part4.Ariadne.BinaryData
import Formal.SHIGURE.Part4.Ariadne.AssemblyScope

/-! # Local restrictions at empty scope in Example 11.15

## Implementation notes

The full subcategory selects objects satisfying the empty permission
condition and retains every comparison between them. Deleting a forbidden
edge would discard the square constraining the middle vertex. Replacing
each side in advance by a singleton would assume the rigidity that must
be proved from those squares.
-/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory

/-- The reference operations solve the empty list of face equations. -/
def reference (U : Closed cells) : LocalSolution diagram ends U where
  h := 0
  equation := funext fun f => f.val.elim

/-- At empty permission every retained candidate has zero correction.
The full subcategory retains every reidentification between such repairs. -/
def frozenAt (U : Closed cells) : ObjectProperty (LocalRepair diagram ends U) :=
  fun a => a.solve.h = 0

/-- This tests exactly the forbidden edges of the presentation. -/
theorem frozen_iff (U : Closed cells) (a : LocalRepair diagram ends U) :
    frozenAt U a ↔ ∀ (d : design.Candidate) (h : d.val ∈ U.edges),
      d ∉ (∅ : Set design.Candidate) → a.solve.h.val ⟨d.val,h⟩ = 0 := by
  constructor
  · intro ha d h _
    exact congrFun (congrArg Subtype.val (show a.solve.h = 0 from ha)) ⟨d.val,h⟩
  · intro h
    exact Subtype.ext (funext fun d => h ⟨d.val,trivial⟩ d.property (by simp))

/-- Local groupoid with both names forbidden. -/
abbrev Frozen (U : Closed cells) := ObjectProperty.FullSubcategory (frozenAt U)

/-- Keep the inverses of all comparisons in the full subcategory. -/
instance frozenGroupoid (U : Closed cells) : Groupoid (Frozen U) :=
  Groupoid.ofFullyFaithfulToGroupoid (ObjectProperty.ι (frozenAt U))
    (ObjectProperty.fullyFaithfulι (frozenAt U))

/-- At most one object, without any assertion yet about its arrows. -/
def frozenUnique (U : Closed cells) : Unique (Frozen U) where
  default := ⟨(reference U).realize, by
    change (reference U).realize.solve.h = 0
    rw [LocalSolution.solve_realize]
    rfl⟩
  uniq a := by
    apply ObjectProperty.FullSubcategory.ext
    apply (localRepairEquiv diagram ends U).injective
    apply LocalSolution.ext
    exact (show a.obj.solve.h = 0 from a.property).trans
      (show (reference U).realize.solve.h = 0 by rw [LocalSolution.solve_realize]; rfl).symm

end SHIGURE.Ariadne.TwoStep
