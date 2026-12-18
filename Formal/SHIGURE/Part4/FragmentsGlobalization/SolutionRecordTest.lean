import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionArrow
import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryImageTest

/-! # State records with and without domain preservation in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Opposite Queries

namespace Test
open Queries.Test

/-- A singleton space of possible complete image sheets. -/
def oneSheet : Unitᵒᵖ ⥤ Type := (CategoryTheory.Functor.const _).obj Unit

/-- The only observed function on the underlying sort is the identity. -/
def recorded (b : Bool) : Records oneSheet (Target (A := model true) (model b))
    (fun _ => Set.univ) where
  inc _ _ _ := trivial
  data i _ := ids b i
  cut _ _ _ _ := rfl

/-- A section of the finite solution diagram yields an actual map. -/
theorem retained :
    ∃ x : oneSheet.sections, ∃! f : StructureMap (model true) (model true),
      ∀ i k (p : k ∈ (Set.univ : Set (State (model true)))),
        f.onSort k.1 k.2 = (recorded true).sheet x i k p := by
  haveI : ∀ i, Nonempty (oneSheet.obj i) := fun _ => ⟨()⟩
  haveI : ∀ i, Finite (oneSheet.obj i) := fun _ => inferInstanceAs (Finite Unit)
  exact (recorded true).map (fun _ => ⟨(),trivial⟩) (fun _ => valid)

/-- A coherent choice of state images alone does not ensure preservation. -/
theorem discarded :
    ∃ x : oneSheet.sections, ¬ Checks ((recorded false).sheet x) :=
  ⟨⟨fun _ => (),fun _ => rfl⟩,invalid⟩

end Test

end SHIGURE.Solutions
