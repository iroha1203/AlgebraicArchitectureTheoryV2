import Formal.SHIGURE.Part4.DoubleDescent.InclusionRead
import Formal.SHIGURE.Part1.Contexts
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The native comparison for declaration covers

## Implementation notes

Definition 10.2 allows arbitrary overlap isomorphisms, so the target is
the descent category of the Chapter 3 model presheaf. The strict matching
category of Chapter 3 only handles equal reducts. Its uniqueness argument
still applies to global arrows because projection to each piece recovers
the original restriction functor.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)

/-- The declaration direction of Theorem 10.3 sends native models and all
their structure maps to the descent data of Definition 10.2. -/
def comparison : Models U ⥤ Data (modelPresheaf P) cover.piece :=
  Inclusion.comparison (modelPresheaf P) (U := cover.piece) (X := U) cover.subset

/-- Projecting the comparison to a piece recovers equation (3.1) as a functor. -/
theorem comparison_project (i : cover.Index) :
    comparison cover ⋙ Data.project i = DeclarationContext.res (cover.subset i) :=
  rfl

/-- Setting 10.1 retains the entire carrier of every sort present on a piece. -/
theorem comparison_carrier (A : Models U) (i : cover.Index) (s : P.signature.SortType)
    (keep : Declaration.sort s ∈ (cover.piece i).declarations) :
    (show Models (cover.piece i) from ((comparison cover).obj A).obj i).obj.carrier s =
      A.obj.carrier s :=
  A.obj.restrict_carrier (cover.subset i) keep

/-- At each piece the comparison acts on arbitrary arrows by the Chapter 3 reduct. -/
theorem comparison_map_app {A B : Models U} (f : A ⟶ B) (i : cover.Index) :
    ((comparison cover).map f).app i = (DeclarationContext.res (cover.subset i)).map f :=
  rfl

/-- Uniqueness of global arrows in Theorem 10.3 follows from the cover
property used in Theorem 3.5, including for noninvertible arrows. -/
instance comparisonFaithful : (comparison cover).Faithful where
  map_injective := by
    intro A B f g h
    apply cover.maps_eq_of_restrict_eq
    intro i
    rw [← comparison_map_app cover f i, ← comparison_map_app cover g i, h]

end SHIGURE.Inclusion.Native
