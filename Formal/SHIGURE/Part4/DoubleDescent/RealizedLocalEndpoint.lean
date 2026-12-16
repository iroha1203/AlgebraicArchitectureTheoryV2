import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalLocality
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentOrders

/-! # Endpoint evaluation on the primitive change records of Theorem 10.8

## Implementation notes

An edge with source and target vertices represents the state map.
Keeping the selected vertex arbitrary covers both endpoint choices.
Restriction of the complete diagram commutes with each such evaluation.
Use the comparison groupoid of the realization as the endpoint.
-/

noncomputable section
namespace SHIGURE.RealizedLocal
open CategoryTheory ConstrainedChanges EvaluatedDescent PrimitiveLocal Reconstruction
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]

/-- Read one end of a change from the admissible diagram. -/
def endpoint (H : Tests J) (P : J → ObjectProperty A) (x : J) :
    (accepts H P).FullSubcategory ⥤ Core A :=
  (accepts H P).ι ⋙ ((evaluation J A).obj x).core

variable {H : Tests J} {P : J → ObjectProperty A} {Q : J → ObjectProperty B}
  {R : A ⥤ B}
  (h : Local (DiagramDescent.diagrams J R) (accepts H P) (accepts H Q))

/-- Evaluating after restriction reads the same vertex with the same comparison. -/
def square (x : J) : h.allowed ⋙ endpoint H Q x ≅ endpoint H P x ⋙ R.core :=
  Iso.refl _

/-- All marked changes descend, for either choice of endpoint. -/
theorem marked [R.IsEquivalence] (x : J) (a : Core A) :
    (MarkedDescent.restrict (square h x) (Iso.refl (R.core.obj a))).IsEquivalence := by
  letI := h.effective
  letI : R.core.IsEquivalence := (inferInstance : R.asEquivalence.core.functor.IsEquivalence)
  exact MarkedDescent.isEquivalence _ _

end SHIGURE.RealizedLocal
