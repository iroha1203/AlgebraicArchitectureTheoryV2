import Formal.SHIGURE.Part4.Ariadne.CycleInputMotion
import Formal.SHIGURE.Part4.Ariadne.CycleInputCover
import Formal.SHIGURE.Part4.Ariadne.BinaryData
import Formal.SHIGURE.Part4.Ariadne.AssemblyScope

/-! # Scoped local comparisons in Example 11.16

## Implementation notes

The full subcategory enforces permissions on objects. This retains the
comparison square at each forbidden edge and its effect on the two vertex
labels. Deleting the edge would give two independent translations even
on a single side, changing the restriction homomorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (T : A ≃ₗ[F] A)

/-- The reference correction on every piece is zero. -/
def reference (U : Closed cells) : LocalSolution (diagram T) emptyPart U where
  h := 0
  equation := funext fun i => i.val.elim

/-- Keep every comparison of local objects vanishing on forbidden edges. -/
def permitted (S : Set design.Candidate) (U : Closed cells) :
    ObjectProperty (LocalRepair (diagram T) emptyPart U) :=
  fun a => ∀ d : U.edges, (⟨d.val,trivial⟩ : design.Candidate) ∉ S → a.solve.h.val d = 0

/-- Scoped groupoid on one side. -/
abbrev Side (S : Set design.Candidate) (i : Bool) :=
  ObjectProperty.FullSubcategory (permitted T S (part i))

/-- Every inverse stays in the full subcategory. -/
instance sideGroupoid (S : Set design.Candidate) (i : Bool) : Groupoid (Side T S i) :=
  Groupoid.ofFullyFaithfulToGroupoid (ObjectProperty.ι (permitted T S (part i)))
    (ObjectProperty.fullyFaithfulι (permitted T S (part i)))

/-- The reference object is always permitted. -/
def origin (S : Set design.Candidate) (i : Bool) : Side T S i :=
  ⟨(reference T (part i)).realize, by
    intro d _
    rw [LocalSolution.solve_realize]
    rfl⟩

/-- At empty scope only the reference object remains on each side. -/
theorem empty_side (i : Bool) (a : Side T ∅ i) : a = origin T ∅ i := by
  apply ObjectProperty.FullSubcategory.ext
  apply (localRepairEquiv (diagram T) emptyPart (part i)).injective
  apply LocalSolution.ext
  exact Subtype.ext (funext fun d =>
    (a.property d (by simp)).trans ((origin T ∅ i).property d (by simp)).symm)

end SHIGURE.Ariadne.RoundTrip
