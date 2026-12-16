import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalLocality

/-! # Comparison generators and relations in the primitive class of Definition 10.7

## Implementation notes

Use all component isomorphisms of the diagrams as generators.
A relation means equality of the induced natural isomorphisms.
This choice tests equality on the record including witnesses, without
requiring a normal form for comparison words.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory ConstrainedChanges
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
variable (H : Tests J) (P : J → ObjectProperty A)
attribute [local instance] output

/-- The graph of the actual record comparisons, with relations on parallel words. -/
def presentation : RulePresentation (rules H P) where
  graph := RuleComparisonGraph.recordArrows _
  relation := fun _ _ f g =>
    (RuleComparisonGraph.recordArrows (rules H P)).freeEvaluation.map f =
    (RuleComparisonGraph.recordArrows (rules H P)).freeEvaluation.map g

/-- Every specified relation is sound on the independent record groupoid. -/
theorem relations : RelationsSound (presentation H P) :=
  fun _ _ _ _ h => h

/-- Proposition 8.2 supplies the comparison functor from the quotient syntax. -/
def evaluate : SyntaxGroupoid (presentation H P) ⥤ AdmissibleGroupoid (rules H P) (admissible H P) :=
  evaluationFunctor _ _ (sound H P) (relations H P)

/-- A relation is detected on all vertices, including witness vertices. -/
theorem relation_iff {x y : FreeRuleGroupoid (presentation H P).graph} (f g : x ⟶ y) :
    (presentation H P).relation f g ↔
      ∀ j, ((presentation H P).graph.freeEvaluation.map f).iso.hom.app j =
        ((presentation H P).graph.freeEvaluation.map g).iso.hom.app j := by
  change (presentation H P).graph.freeEvaluation.map f =
    (presentation H P).graph.freeEvaluation.map g ↔ _
  refine ⟨fun h j => by rw [h], fun h => ?_⟩
  exact Core.hom_ext (NatTrans.ext (funext h))

end SHIGURE.PrimitiveLocal
