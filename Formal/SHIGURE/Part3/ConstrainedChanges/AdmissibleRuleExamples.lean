import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules
import Formal.SHIGURE.Part2.Families.AffineExamples
import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Mathlib.CategoryTheory.InducedCategory

/-! # Admissible-rule soundness and comparison examples

Numbered Chapter 8 examples and the required positive/negative instances.
-/

universe u v

noncomputable section

namespace SHIGURE.ConstrainedChanges.Examples

open CategoryTheory CategoryTheory.Limits

/-- A zero-argument rule shape, used to check that nullary rule
soundness is neither omitted nor built into candidate evaluation. -/
def nullaryRuleShape : RuleShape.{0} where
  TypeName := PUnit
  outputType := PUnit.unit
  Rule := PUnit
  arity := fun _ => 0
  inputType := fun _ i => Fin.elim0 i
  resultType := fun _ => PUnit.unit

/-- Independent raw rules may return either Boolean value, even if
the chosen semantic predicate later admits only one value. -/
def nullaryBooleanRule (value : Bool) : RuleData nullaryRuleShape where
  Data := fun _ => Bool
  Parameter := fun _ => PUnit
  domain := fun _ => Set.univ
  interpret := fun _ _ => value

/-- The semantic predicate is specified without any reference to
the generator or to its output value. -/
def booleanAllowed (value : Bool) : AdmissibleData (nullaryBooleanRule value) :=
  fun _ => {true}

/-- A nullary rule satisfying Proposition 8.2's actual local premise. -/
theorem nullary_rule_locallySound :
    LocallySound (nullaryBooleanRule true) (booleanAllowed true) := by
  intro r p x hd hx
  rfl

/-- A nullary counterinstance: a closed candidate exists, but its
evaluation violates the independent admissibility predicate. -/
theorem nullary_rule_not_locallySound :
    ¬ LocallySound (nullaryBooleanRule false) (booleanAllowed false) := by
  intro h
  have bad := h PUnit.unit PUnit.unit (fun i => Fin.elim0 i) (Set.mem_univ _)
    (fun i => Fin.elim0 i)
  exact Bool.false_ne_true bad

/-- Two distinct records whose comparison groupoid identifies them. -/
abbrev IsomorphicBooleanRecords :=
  InducedCategory (Discrete PUnit.{1}) (fun _ : Bool => Discrete.mk PUnit.unit)

/-- A rule system on independently specified comparison records. -/
def comparableNullaryRule : RuleData nullaryRuleShape where
  Data := fun _ => IsomorphicBooleanRecords
  Parameter := fun _ => PUnit
  domain := fun _ => Set.univ
  interpret := fun _ _ => true

/-- The output-record groupoid is the existing induced groupoid; expose
it through the raw-rule data projection for type-class inference. -/
instance comparableNullaryRecordGroupoid :
    Groupoid (comparableNullaryRule.Data nullaryRuleShape.outputType) :=
  inferInstanceAs (Groupoid IsomorphicBooleanRecords)

/-- Comparison invariance has a positive instance for all records. -/
theorem all_records_comparisonInvariant :
    ComparisonInvariant comparableNullaryRule (fun _ => Set.univ) := by
  intro x y f
  exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩

/-- Choosing just one of two isomorphic records violates the separate
comparison-invariance requirement of Definition 8.1. -/
theorem one_record_not_comparisonInvariant :
    ¬ ComparisonInvariant comparableNullaryRule (fun _ => {true}) := by
  intro h
  have bad := (h (x := true) (y := false) (InducedCategory.homMk (𝟙 _))).1 rfl
  exact Bool.false_ne_true bad

/-- Example 8.3: forgetting the two rule names evaluates both candidates
to the same identity change. -/
def forgetRuleNames : Discrete Bool ⥤ Discrete PUnit.{1} :=
  (Functor.const (Discrete Bool)).obj ⟨PUnit.unit⟩

/-- Example 8.3: the semantic identity comparison has no syntactic lift. -/
theorem forgetRuleNames_not_full : ¬ forgetRuleNames.Full := by
  intro h
  letI := h
  let f : Discrete.mk false ⟶ Discrete.mk true :=
    forgetRuleNames.preimage (𝟙 (Discrete.mk PUnit.unit))
  exact Bool.false_ne_true (Discrete.eq_of_hom f)

/-- The corrected comparison graph of Example 8.3 has exactly one
comparison between each ordered pair of rule names. -/
abbrev IdentifiedRuleNames := InducedCategory (Discrete PUnit.{1}) (fun _ : Bool => Discrete.mk PUnit.unit)

/-- Evaluation after adding the generator and its uniqueness relations. -/
def identifiedRuleNamesEvaluation : IdentifiedRuleNames ⥤ Discrete PUnit.{1} :=
  inducedFunctor (fun _ : Bool => Discrete.mk PUnit.unit)

/-- Example 8.3: comparison completion restores full faithfulness. -/
theorem identifiedRuleNamesEvaluation_fullyFaithful :
    identifiedRuleNamesEvaluation.Full ∧ identifiedRuleNamesEvaluation.Faithful := by
  exact ⟨inferInstanceAs ((inducedFunctor
    (fun _ : Bool => Discrete.mk PUnit.unit)).Full),
    inferInstanceAs ((inducedFunctor
      (fun _ : Bool => Discrete.mk PUnit.unit)).Faithful)⟩

/-- Example 8.3's alternative: retaining the rule name in the semantic
record gives the identity equivalence of the two discrete records. -/
theorem retainedRuleNames_fullyFaithful :
    (𝟭 (Discrete Bool)).Full ∧ (𝟭 (Discrete Bool)).Faithful := by
  exact ⟨inferInstance, inferInstance⟩

/-- The two named candidates of Example 8.3, kept as genuine quiver
vertices to specify the added comparison generator explicitly. -/
@[ext]
structure TwoRuleVertex where
  name : Bool

/-- The added comparison generator goes from rule `false` to rule `true`.
Its inverse is supplied by the free groupoid, not a second generator. -/
instance twoRuleComparisonQuiver : Quiver TwoRuleVertex :=
  ⟨fun x y => PLift (x.name = false ∧ y.name = true)⟩

/-- The explicit uniqueness relations of Example 8.3 identify every
parallel comparison word after adding the comparison generator. -/
def ruleNameUniquenessRelation : HomRel (Quiver.FreeGroupoid TwoRuleVertex) :=
  fun _ _ _ _ => True

/-- The corrected syntax is an actual free-groupoid presentation with
the newly added generator and the explicit uniqueness relations. -/
abbrev CompletedRuleSyntax := CategoryTheory.Quotient ruleNameUniquenessRelation

/-- Each newly added generator evaluates to the identity comparison
of the original semantic identity change. -/
def completedRuleFreeEvaluation : Quiver.FreeGroupoid TwoRuleVertex ⥤ Discrete PUnit.{1} :=
  Quiver.FreeGroupoid.lift
    { obj := fun _ => ⟨PUnit.unit⟩
      map := fun _ => 𝟙 _ }

/-- Evaluate the explicitly completed presentation after quotienting by
its uniqueness relations. -/
def completedRuleEvaluation : CompletedRuleSyntax ⥤ Discrete PUnit.{1} :=
  CategoryTheory.Quotient.lift ruleNameUniquenessRelation completedRuleFreeEvaluation
    (by intros; subsingleton)

/-- The single added generator and its formal inverse connect any two
rule names before the explicit uniqueness relations are imposed. -/
private def twoRuleFreeComparison (x y : Quiver.FreeGroupoid TwoRuleVertex) : x ⟶ y := by
  rcases x with ⟨⟨x⟩⟩
  rcases y with ⟨⟨y⟩⟩
  cases x <;> cases y
  · exact 𝟙 _
  · exact (Quiver.FreeGroupoid.of TwoRuleVertex).map (PLift.up ⟨rfl, rfl⟩)
  · exact Groupoid.inv
      ((Quiver.FreeGroupoid.of TwoRuleVertex).map (PLift.up ⟨rfl, rfl⟩))
  · exact 𝟙 _

/-- Example 8.3 with the actual added generator and quotient relations:
evaluation now recovers every semantic comparison faithfully. -/
theorem completedRuleEvaluation_isEquivalence : completedRuleEvaluation.IsEquivalence := by
  letI hom_subsingleton (x y : CompletedRuleSyntax) : Subsingleton (x ⟶ y) :=
    ⟨fun f g => Quot.inductionOn f fun f' => Quot.inductionOn g fun g' =>
      CategoryTheory.Quotient.sound ruleNameUniquenessRelation (by trivial)⟩
  letI : completedRuleEvaluation.Faithful :=
    ⟨fun _ => Subsingleton.elim _ _⟩
  letI : completedRuleEvaluation.Full :=
    ⟨fun {x y} f =>
      ⟨(CategoryTheory.Quotient.functor ruleNameUniquenessRelation).map
        (twoRuleFreeComparison x.as y.as), Subsingleton.elim _ _⟩⟩
  letI : completedRuleEvaluation.EssSurj :=
    ⟨fun y => ⟨⟨⟨⟨false⟩⟩⟩, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩


/-- Raw closed syntax for a Boolean nullary rule, with no semantic
admissibility certificate built into the expression. -/
def nullaryBooleanExpression (value : Bool) :
    RuleExpr (nullaryBooleanRule value) PUnit.unit :=
  .app PUnit.unit PUnit.unit (fun i => Fin.elim0 i)

/-- Positive raw evaluation instance: the actual nullary constructor
uses the declared interpretation on its unrestricted domain. -/
theorem nullary_boolean_evaluates (value : Bool) :
    RuleEvaluates (nullaryBooleanExpression value) value :=
  .app (R := nullaryBooleanRule value) PUnit.unit PUnit.unit
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (Set.mem_univ _)

/-- Negative value instance: the same raw expression cannot evaluate
to a different Boolean value. -/
theorem nullary_true_not_evaluates_false :
    ¬ RuleEvaluates (nullaryBooleanExpression true) false := by
  intro h
  exact Bool.false_ne_true (ruleEvaluates_unique (nullary_boolean_evaluates true) h).symm

/-- A raw nullary interpretation with an empty application domain. -/
def undefinedNullaryBooleanRule : RuleData nullaryRuleShape where
  Data := fun _ => Bool
  Parameter := fun _ => PUnit
  domain := fun _ => ∅
  interpret := fun _ x => False.elim x.property

/-- Negative definedness instance: the raw expression has no value
because its original application domain is empty. -/
theorem undefined_nullary_not_evaluates (value : Bool) :
    ¬ RuleEvaluates
      (RuleExpr.app (R := undefinedNullaryBooleanRule) PUnit.unit PUnit.unit
        (fun i => Fin.elim0 i)) value := by
  intro h
  obtain ⟨values, defined, _, _⟩ :=
    (ruleEvaluates_app_iff (R := undefinedNullaryBooleanRule)
      PUnit.unit PUnit.unit (fun i => Fin.elim0 i) value).1 h
  exact defined

/-- The actual rank-one affine realization category from Part II. -/
abbrev IntegerLineModels :=
  RealizationFamilies.AffineRealization RealizationFamilies.Examples.lineLaws
    (fun _ => 1) (RingHom.id ℤ)

/-- The identity change of the existing Part II integer-line model. -/
def integerIdentityChange : SemanticChanges.ChangeGroupoid IntegerLineModels :=
  SemanticChanges.change _ (𝟙 RealizationFamilies.Examples.integerLine)

/-- A genuine comparison of the identity change: negate both endpoints
using the structured automorphism constructed in Part II. -/
def integerNegationComparison : integerIdentityChange ⟶ integerIdentityChange :=
  (Core.isoMk (Arrow.isoMk RealizationFamilies.Examples.negateLine
    RealizationFamilies.Examples.negateLine (by
      change RealizationFamilies.Examples.negateLine.hom ≫
        𝟙 RealizationFamilies.Examples.integerLine =
        𝟙 RealizationFamilies.Examples.integerLine ≫
          RealizationFamilies.Examples.negateLine.hom
      rw [Category.comp_id, Category.id_comp]))).hom

/-- The actual comparison is nonidentity, detected by its source
component and the independently proved Part II negation theorem. -/
theorem integerNegationComparison_ne_id : integerNegationComparison ≠ 𝟙 integerIdentityChange := by
  intro h
  exact RealizationFamilies.Examples.negateLine_ne_id
    (congrArg (fun f : integerIdentityChange ⟶ integerIdentityChange => f.iso.hom.left) h)

/-- A one-object presentation that retains every actual comparison of
the integer identity change, including its nontrivial automorphism. -/
abbrev IntegerIdentityRecords := InducedCategory
  (SemanticChanges.ChangeGroupoid IntegerLineModels) (fun _ : PUnit => integerIdentityChange)

/-- A primitive nullary rule returning the actual identity-change record.
Its semantic comparisons remain the comparisons of the original model. -/
def integerIdentityRule : RuleData nullaryRuleShape where
  Data := fun _ => IntegerIdentityRecords
  Parameter := fun _ => PUnit
  domain := fun _ => Set.univ
  interpret := fun _ _ => PUnit.unit

/-- Expose the induced actual change groupoid through the raw data. -/
instance integerIdentityRuleGroupoid :
    Groupoid (integerIdentityRule.Data nullaryRuleShape.outputType) :=
  inferInstanceAs (Groupoid IntegerIdentityRecords)

/-- The nullary constructor itself proves that this candidate evaluates. -/
def integerIdentityCandidate : RuleCandidate integerIdentityRule PUnit.unit :=
  ⟨.app PUnit.unit PUnit.unit (fun i => Fin.elim0 i), ⟨PUnit.unit,
    .app (R := integerIdentityRule) PUnit.unit PUnit.unit
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (Set.mem_univ _)⟩⟩

/-- The loop graph has the actual negation comparison as the meaning
of each primitive edge. No relation or soundness is a graph field. -/
def integerLoopGraph : RuleComparisonGraph integerIdentityRule where
  Edge _ _ := PUnit.{1}
  meaning _ := InducedCategory.homMk integerNegationComparison

/-- The free-groupoid vertex of the actual nullary candidate. -/
def integerLoopVertex : FreeRuleGroupoid integerLoopGraph :=
  (Quiver.FreeGroupoid.of (RuleVertex integerLoopGraph)).obj ⟨integerIdentityCandidate⟩

/-- The original loop generator as an arrow in mathlib's free groupoid. -/
def integerRuleLoop : integerLoopVertex ⟶ integerLoopVertex :=
  (Quiver.FreeGroupoid.of (RuleVertex integerLoopGraph)).map PUnit.unit

/-- Free evaluation sends the actual generator to the specified
nonidentity comparison, by mathlib's free-groupoid universal property. -/
theorem integerRuleLoop_evaluation :
    integerLoopGraph.freeEvaluation.map integerRuleLoop =
      InducedCategory.homMk (F := fun _ : PUnit => integerIdentityChange)
        integerNegationComparison := by
  simpa only [Prefunctor.comp_map, Functor.toPrefunctor_map, Quiver.homOfEq_rfl] using
    Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec integerLoopGraph.prefunctor)
      (show (⟨integerIdentityCandidate⟩ : RuleVertex integerLoopGraph) ⟶
        ⟨integerIdentityCandidate⟩ from PUnit.unit)

/-- A specified relation cancels the primitive loop against its formal
inverse. This is a nonempty relation on the actual comparison graph. -/
inductive IntegerCancellationRelation : HomRel (FreeRuleGroupoid integerLoopGraph)
  | cancellation : IntegerCancellationRelation
      (integerRuleLoop ≫ Groupoid.inv integerRuleLoop) (𝟙 integerLoopVertex)

/-- A specified relation that incorrectly collapses actual negation
to the identity comparison. Its failure is tested independently below. -/
inductive IntegerCollapseRelation : HomRel (FreeRuleGroupoid integerLoopGraph)
  | collapse : IntegerCollapseRelation integerRuleLoop (𝟙 integerLoopVertex)

/-- The cancellation presentation keeps the raw actual comparison
and imposes only the declared loop-inverse relation. -/
def integerCancellationPresentation : RulePresentation integerIdentityRule where
  graph := integerLoopGraph
  relation := IntegerCancellationRelation

/-- The collapse presentation uses exactly the same primitive data and
graph while changing just the specified parallel-word relation. -/
def integerCollapsePresentation : RulePresentation integerIdentityRule where
  graph := integerLoopGraph
  relation := IntegerCollapseRelation

/-- Positive relation-soundness instance: evaluating a loop followed
by its inverse gives the identity of the original actual record. -/
theorem integer_cancellation_relationsSound : RelationsSound integerCancellationPresentation := by
  intro x y f g h
  cases h
  rw [Groupoid.comp_inv]

/-- Negative relation-soundness instance: the proposed loop collapse
would identify the actual nontrivial negation with the identity. -/
theorem integer_collapse_not_relationsSound : ¬ RelationsSound integerCollapsePresentation := by
  intro h
  have bad := h integerLoopVertex integerLoopVertex integerRuleLoop
    (𝟙 integerLoopVertex) IntegerCollapseRelation.collapse
  change integerLoopGraph.freeEvaluation.map integerRuleLoop =
    integerLoopGraph.freeEvaluation.map (𝟙 integerLoopVertex) at bad
  rw [integerRuleLoop_evaluation, CategoryTheory.Functor.map_id] at bad
  have actualBad : integerNegationComparison = 𝟙 integerIdentityChange :=
    congrArg (fun f : integerLoopGraph.freeEvaluation.obj integerLoopVertex ⟶
      integerLoopGraph.freeEvaluation.obj integerLoopVertex => f.hom) bad
  exact integerNegationComparison_ne_id actualBad


end SHIGURE.ConstrainedChanges.Examples
