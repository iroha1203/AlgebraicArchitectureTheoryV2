import Formal.SHIGURE.Part3.ConstrainedChanges.StrictDiagramCompletion
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

/-! # Actual cocones as fixed-diagram completions

## Implementation notes

Adjoining one terminal vertex to a diagram gives the ordinary cocone shape.
For a span this is the commutative square of Example 8.13. The independent
objects remain mathlib cocones, including all their apex morphisms.
-/

universe u v u₁ v₁
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
variable {K : Type u} [Category.{v} K] {A : Type u₁} [Category.{v₁} A]

/-- Adjoin the apex of the whole fixed diagram using mathlib's actual cocone lift. -/
def coconeCompletionDiagram (d : K ⥤ A) (c : Cocone d) : WithTerminal K ⥤ A :=
  WithTerminal.lift d (fun k => c.ι.app k) (fun _ _ f => by simp)

/-- The original diagram and its specified identity components remain fixed. -/
def coconeCompletion (d : K ⥤ A) (c : Cocone d) :
    DiagramCompletion (WithTerminal.incl : K ⥤ WithTerminal K) d :=
  diagramCompletionObj _ d (coconeCompletionDiagram d c)
    (WithTerminal.inclLift d (fun k => c.ι.app k) (fun _ _ f => by simp))

/-- The square with two fixed edges is the cocone shape of their actual span. -/
abbrev FixedSquareCompletion {a b c : A} (f : a ⟶ b) (g : a ⟶ c) :=
  DiagramCompletion (WithTerminal.incl : WalkingSpan ⥤ WithTerminal WalkingSpan) (span f g)

/-- Every actual commutative square yields a completion retaining all fixed vertices and edges. -/
def pushoutCoconeCompletion {a b c : A} (f : a ⟶ b) (g : a ⟶ c)
    (s : PushoutCocone f g) : FixedSquareCompletion f g :=
  coconeCompletion (span f g) s

end SHIGURE.ConstrainedChanges
