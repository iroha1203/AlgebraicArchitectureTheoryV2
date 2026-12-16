import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentData
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalData

/-! # Detecting primitive conditions in Definition 10.7

## Implementation notes

Postcomposition sends each path to its image under the comparison functor.
Faithfulness detects equations even on noninvertible paths. Reflection of
isomorphisms applies only to the edges marked as identifications.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory ConstrainedChanges
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]

/-- For Definition 10.7, vertexwise detection along the descent equivalence
extends to all primitive tests on the diagram, including chosen witnesses. -/
theorem test (H : Tests J) (R : A ⥤ B) [R.IsEquivalence]
    (P : J → ObjectProperty A) (Q : J → ObjectProperty B)
    (detect : ∀ j X, P j X ↔ Q j (R.obj X)) (X : Record J A) :
    accepts H P X ↔ accepts H Q ((DiagramDescent.diagrams J R).obj X) := by
  constructor
  · rintro ⟨vertices, equations, identifications⟩
    refine ⟨fun j => (detect j (X.of.obj j)).mp (vertices j), ?_, ?_⟩
    · intro x y f g h
      exact (R.map_injective_iff (X.of.map f) (X.of.map g)).mpr (equations f g h)
    · intro x y f h
      exact (isIso_iff_of_reflects_iso (X.of.map f) R).mpr (identifications f h)
  · rintro ⟨vertices, equations, identifications⟩
    refine ⟨fun j => (detect j (X.of.obj j)).mpr (vertices j), ?_, ?_⟩
    · intro x y f g h
      exact (R.map_injective_iff (X.of.map f) (X.of.map g)).mp (equations f g h)
    · intro x y f h
      exact (isIso_iff_of_reflects_iso (X.of.map f) R).mp (identifications f h)

end SHIGURE.PrimitiveLocal
