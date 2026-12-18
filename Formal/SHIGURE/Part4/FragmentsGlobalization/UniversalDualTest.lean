import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFinite
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-! # Finite and infinite lifting tests at the specified point -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open SemanticChanges.AffineProtocol.FiniteFragment

namespace Test
open CountableTower

/-- All infinitesimal terminal values lift the finite alternating problem. -/
theorem alternating_finite (n : ℕ) (m : ℤ) :
    ∃ g : Protocol.Stage (algebraMap S (Thick alternating) ∘ y) n,
      Protocol.terminal _ n g = infinitesimal alternating m ∧
      ∀ (i : Fin (n+1)) (x : Thick alternating),
        reduce alternating (stateValue g i x) = reduce alternating x :=
  finite_lift alternating n _ rfl

/-- The same base change has no global lift. -/
theorem alternating_empty : IsEmpty (Lifts alternating) :=
  ⟨fun p => no_alternating_arrow ⟨changes alternating p⟩⟩

/-- For zero parameters the identity gives a global lift. -/
theorem trivial_lift : Nonempty (Lifts (fun _ => 0)) :=
  ⟨(changes _).symm (CategoryTheory.CategoryStruct.id _)⟩

end Test

end SHIGURE.Universal
