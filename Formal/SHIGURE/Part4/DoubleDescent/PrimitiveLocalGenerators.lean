import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalPresentation
import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalRestriction

/-! # Transport of comparison generators in Definition 10.7

## Implementation notes

A comparison generator is a structural comparison of the two evaluated
candidates. Transport the endpoints by the actual equation for candidate
evaluation from Proposition 8.2, then apply the restriction to the map.
Faithfulness detects equality as well as preserving it.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory ConstrainedChanges
universe u v w t i j
variable {A B : Type u} [Category.{v} A] [Category.{v} B]
  {J : Type i} [Category.{j} J]
  (H : Tests J) (P : J → ObjectProperty A) (R : A ⥤ B) [R.IsEquivalence]
  (Q : J → ObjectProperty B) (detect : ∀ j X, P j X ↔ Q j (R.obj X))
attribute [local instance] output

/-- Restricting candidates commutes with their semantic evaluation. -/
theorem candidate (x : RuleCandidate (rules H P) shape.outputType) :
    ((ruleMap H P R Q detect).candidate x).eval =
      (DiagramDescent.diagrams J R).obj x.eval :=
  (ruleMap H P R Q detect).eval_candidate x

variable {x y : RuleCandidate (rules H P) shape.outputType}

/-- Transport each component generator and keep the new candidate endpoints. -/
def generator (f : (presentation H P).graph.Edge x y) :
    (presentation H Q).graph.Edge ((ruleMap H P R Q detect).candidate x)
      ((ruleMap H P R Q detect).candidate y) :=
  eqToHom (candidate H P R Q detect x) ≫ (DiagramDescent.diagrams J R).map f ≫
    eqToHom (candidate H P R Q detect y).symm

/-- The transport of comparison generators reflects equality. -/
theorem generator_injective : Function.Injective (generator H P R Q detect (x := x) (y := y)) := by
  letI := DiagramDescent.effective R J
  intro f g h
  exact (DiagramDescent.diagrams J R).map_injective
    ((cancel_mono (eqToHom (candidate H P R Q detect y).symm)).mp
      ((cancel_epi (eqToHom (candidate H P R Q detect x))).mp h))

/-- The relation on parallel words is equivalent to equality after
transporting their induced comparisons to the local candidate endpoints. -/
theorem words {a b : FreeRuleGroupoid (presentation H P).graph} (f g : a ⟶ b) :
    (presentation H P).relation f g ↔
      generator H P R Q detect (x := a.as.candidate) (y := b.as.candidate)
          ((presentation H P).graph.freeEvaluation.map f) =
        generator H P R Q detect (x := a.as.candidate) (y := b.as.candidate)
          ((presentation H P).graph.freeEvaluation.map g) :=
  (generator_injective H P R Q detect).eq_iff.symm

end SHIGURE.PrimitiveLocal
