import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalInput
import Formal.SHIGURE.Part4.DoubleDescent.RealizedLocalConditional

/-! # Conditional change using the two orders of the grid of Theorem 10.6

## Implementation notes

Allow the evaluation predicates to differ from the admissibility
predicates even when the shapes agree. Both record diagrams have
vertices in the same realization category. This lets each component
use the original grid comparison directly.
-/

noncomputable section
namespace SHIGURE.RealizedLocal
open CategoryTheory ConstrainedChanges EvaluatedDescent PrimitiveLocal Reconstruction
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
universe m n
namespace Input
variable (D : Input J A B) (H : Tests J)
  {K : Type m} [Category.{n} K]
  {H' : Tests K} {V : K → ObjectProperty A} {W : K → ObjectProperty B}
  (k : Local (DiagramDescent.diagrams K D.R) (accepts H' V) (accepts H' W))
  (x : J) (a : Core A)
  {E : EndpointFiber (endpoint H D.P x) a ⥤ Record K A}
  {E' : EndpointFiber (endpoint H D.Q x) (D.R.core.obj a) ⥤ Record K B}
  (z : MarkedDescent.restrict (square (D.records H) x) (Iso.refl (D.R.core.obj a)) ⋙ E' ≅
    E ⋙ DiagramDescent.diagrams K D.R)
attribute [local instance] equiv

/-- Theorem 10.8 for the conditional fiber over the selected vertex. -/
theorem changes :
    (conditional (D.records H) k (square (D.records H) x) (Iso.refl (D.R.core.obj a)) z).IsEquivalence :=
  RealizedLocal.effective (D.records H) k x a z

/-- The comparison on the entire conditional groupoid is natural in all comparisons. -/
def changeXi :=
  letI : D.R.core.IsEquivalence :=
    (inferInstance : D.R.asEquivalence.core.functor.IsEquivalence)
  conditionalXi (D.records H) k (square (D.records H) x) (Iso.refl (D.R.core.obj a)) z
    (DiagramDescent.liftDiagram D.UC) (DiagramDescent.liftDiagram D.CU)
    (DiagramDescent.liftDiagram D.UC) (DiagramDescent.liftDiagram D.CU)

end Input
end SHIGURE.RealizedLocal
