import Formal.SHIGURE.Part3.ConstrainedChanges.RuleTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleExamples

/-! # Raw positive and negative rule-transport instances

The two independent transport predicates of Definition 8.1 are tested on
actual comparisons of the Part II integer-line identity change. The
nonidentity comparison negates both endpoints. All rule maps and generator
maps below are constructed from raw data; neither transport predicate is
a field of those constructions.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.Examples

open CategoryTheory

/-- The primitive identity transport of the integer-line nullary rule.
Its domain and interpretation equations are checked on the raw tuples. -/
def identityIntegerRuleMap : RuleMap integerIdentityRule integerIdentityRule where
  onData _ x := x
  onParameter _ p := p
  domain_mem _ x := x.property
  interpret_comm _ _ := rfl

/-- Transport every primitive loop to the corresponding primitive loop.
The graph retains the actual nonidentity integer-line comparison. -/
def identityIntegerComparisonMap :
    RuleComparisonMap identityIntegerRuleMap integerLoopGraph integerLoopGraph where
  onGenerator _ := PUnit.unit

/-- Positive relation-transport instance: cancellation is preserved by the
raw generator map, since every functor respects the groupoid inverse law. -/
theorem integer_cancellation_preservesRuleRelations :
    PreservesRuleRelations integerCancellationPresentation integerCancellationPresentation
      identityIntegerComparisonMap := by
  intro x y a b relation
  cases relation
  rw [Groupoid.comp_inv]

/-- Detection lemma for Definition 8.1. Computing the free lift on a positive generator exposes
integer negation before testing whether the collapse relation is preserved. -/
private theorem transported_free_generator {V D : Type*} [Quiver V] [Groupoid D]
    (F : V ⥤q D) {x y : V} (e : x ⟶ y) :
    (Quiver.FreeGroupoid.lift F).map ((Quiver.FreeGroupoid.of V).map e) = F.map e := by
  change (Paths.lift (Quiver.Symmetrify.lift F)).map e.toPosPath = F.map e
  exact Paths.lift_toPath (Quiver.Symmetrify.lift F) e.toPos

/-- The transported primitive loop still evaluates to actual negation,
including when its candidate was recursively transported first. -/
private theorem transported_integer_loop_evaluation :
    integerLoopGraph.freeEvaluation.map
        (identityIntegerComparisonMap.freeFunctor.map integerRuleLoop) =
      InducedCategory.homMk (F := fun _ : PUnit => integerIdentityChange)
        integerNegationComparison := by
  rw [show identityIntegerComparisonMap.freeFunctor.map integerRuleLoop =
      (Quiver.FreeGroupoid.of (RuleVertex integerLoopGraph)).map PUnit.unit from
    transported_free_generator
      (identityIntegerComparisonMap.prefunctor ⋙q
        Quiver.FreeGroupoid.of (RuleVertex integerLoopGraph)) PUnit.unit]
  exact transported_free_generator integerLoopGraph.prefunctor PUnit.unit

/-- Negative relation-transport instance: retaining a primitive loop
cannot transport the collapse relation into the cancellation presentation.
The quotient is detected by evaluation into actual integer-line changes. -/
theorem integer_collapse_not_preservesRuleRelations :
    ¬ PreservesRuleRelations integerCollapsePresentation integerCancellationPresentation
      identityIntegerComparisonMap := by
  intro preserves
  let detection : SyntaxGroupoid integerCancellationPresentation ⥤
      integerIdentityRule.Data nullaryRuleShape.outputType :=
    CategoryTheory.Quotient.lift IntegerCancellationRelation
      integerLoopGraph.freeEvaluation integer_cancellation_relationsSound
  have bad := preserves integerLoopVertex integerLoopVertex integerRuleLoop
    (𝟙 integerLoopVertex) IntegerCollapseRelation.collapse
  have evaluated := detection.congr_map bad
  change integerLoopGraph.freeEvaluation.map
      (identityIntegerComparisonMap.freeFunctor.map integerRuleLoop) =
    integerLoopGraph.freeEvaluation.map
      (identityIntegerComparisonMap.freeFunctor.map (𝟙 integerLoopVertex)) at evaluated
  rw [transported_integer_loop_evaluation, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at evaluated
  have actualBad : integerNegationComparison = 𝟙 integerIdentityChange :=
    congrArg (fun f :
      integerLoopGraph.freeEvaluation.obj
          (identityIntegerComparisonMap.freeFunctor.obj integerLoopVertex) ⟶
        integerLoopGraph.freeEvaluation.obj
          (identityIntegerComparisonMap.freeFunctor.obj integerLoopVertex) => f.hom) evaluated
  exact integerNegationComparison_ne_id actualBad

/-- Equality comparisons in the one-object induced presentation have
identity underlying actual comparisons, independently of equality proofs. -/
private theorem integer_record_eqToHom {x y : IntegerIdentityRecords} (h : x = y) :
    (eqToHom h).hom = 𝟙 integerIdentityChange := by
  rw [InducedCategory.eqToHom_hom, eqToHom_refl]

/-- Positive generator-transport instance: the primitive identity
transport preserves the actual nontrivial negation comparison. -/
theorem integer_identity_generatorTransportSound :
    GeneratorTransportSound identityIntegerComparisonMap
      (𝟭 (integerIdentityRule.Data nullaryRuleShape.outputType)) (fun _ => rfl) := by
  intro x y edge
  apply InducedCategory.hom_ext
  change integerNegationComparison ≫
      (eqToHom (identityIntegerRuleMap.eval_candidate y).symm).hom =
    (eqToHom (identityIntegerRuleMap.eval_candidate x).symm).hom ≫
      integerNegationComparison
  rfl

/-- Raw loops with identity meaning, on exactly the same candidates and
edge sets as the graph whose meaning is actual negation. -/
def integerIdentityMeaningGraph : RuleComparisonGraph integerIdentityRule where
  Edge _ _ := PUnit.{1}
  meaning _ := InducedCategory.homMk (𝟙 integerIdentityChange)

/-- The raw generator map keeps every symbol while changing its meaning
from the identity comparison to actual negation. Its object transport is
still the primitive identity transport. -/
def identityToNegationComparisonMap :
    RuleComparisonMap identityIntegerRuleMap integerIdentityMeaningGraph integerLoopGraph where
  onGenerator _ := PUnit.unit

/-- Negative generator-transport instance: preserving the raw symbols
and objects does not make the incompatible primitive meanings commute. -/
theorem integer_identity_to_negation_not_generatorTransportSound :
    ¬ GeneratorTransportSound identityToNegationComparisonMap
      (𝟭 (integerIdentityRule.Data nullaryRuleShape.outputType)) (fun _ => rfl) := by
  intro sound
  have bad := sound (x := integerIdentityCandidate) (y := integerIdentityCandidate) PUnit.unit
  have underlying := congrArg
    (fun f : (show IntegerIdentityRecords from integerIdentityCandidate.eval) ⟶
      (show IntegerIdentityRecords from
        (identityIntegerRuleMap.candidate integerIdentityCandidate).eval) => f.hom) bad
  have actualBad : 𝟙 integerIdentityChange = integerNegationComparison := by
    simpa only [CategoryTheory.Functor.id_map, InducedCategory.comp_hom,
      InducedCategory.homMk_hom, InducedCategory.eqToHom_hom, eqToHom_refl,
      Category.comp_id, Category.id_comp] using underlying
  exact integerNegationComparison_ne_id actualBad.symm

end SHIGURE.ConstrainedChanges.Examples
