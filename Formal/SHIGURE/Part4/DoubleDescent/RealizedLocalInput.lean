import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalEndpoint
import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentExchange

/-! # Instantiating Theorems 10.3 and 10.6 in Theorem 10.8

## Implementation notes

Package just the input on the realization category. In particular
no field mentions admissible records, completion groupoids, conditional
fibers or a comparison between the two orders. These are constructed
from the same restriction and the two specified local identifications.
-/

noncomputable section
namespace SHIGURE.RealizedLocal
open CategoryTheory ConstrainedChanges EvaluatedDescent PrimitiveLocal Reconstruction
universe u v w t i j m n
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]

/-- The two reconstructions of a realization and one supported test at each vertex. -/
structure Input (J : Type i) (A : Type u) [Category.{v} A] (B : Type w) [Category.{t} B] where
  /-- The restriction to the checked double data. -/
  R : A ⥤ B
  /-- Descent on the realization category. -/
  equiv : R.IsEquivalence
  /-- Recover declarations first. -/
  UC : ∀ X, Lift R X
  /-- Recover coefficients first. -/
  CU : ∀ X, Lift R X
  /-- Vertex conditions before restriction. -/
  P : J → ObjectProperty A
  /-- Their tests on the cells. -/
  Q : J → ObjectProperty B
  /-- Joint detection on the actual charts. -/
  detect : ∀ j X, P j X ↔ Q j (R.obj X)
  /-- The chart conditions are invariant under comparison. -/
  stable : ∀ j {X Y}, (X ≅ Y) → Q j X → Q j Y

namespace Input
variable (D : Input J A B) (H : Tests J)
attribute [local instance] equiv

/-- Locality on raw diagrams, for both change records and evaluation records. -/
theorem records :
    Local (DiagramDescent.diagrams J D.R) (accepts H D.P) (accepts H D.Q) :=
  PrimitiveLocal.locality H D.R D.P D.Q D.detect D.stable

/-- The realization exchange used at each vertex. -/
def xi : Reconstruction.functor D.UC ≅ Reconstruction.functor D.CU :=
  Reconstruction.comparison D.UC D.CU

/-- All completions descend in the underlying realization category. -/
theorem completions {K : Type m} [Category.{n} K] (ι : K ⥤ J) (d : K ⥤ A) :
    (diagramCompletionPostcompose ι d D.R).IsEquivalence :=
  DiagramDescent.completion ι d D.R

end Input
end SHIGURE.RealizedLocal
