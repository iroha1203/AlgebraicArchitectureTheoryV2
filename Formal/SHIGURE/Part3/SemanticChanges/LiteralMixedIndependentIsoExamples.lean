import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedIsoPairEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPairMinimalExamples

/-! # An independent endpoint pair assembles an isomorphism with noninjective H

Theorem 7.6 starts with source identity and target negation between the
constant-false and constant-true models. The two comma arrows are supplied
before the mixed isomorphism; their inverse laws are checked on the original
endpoint carriers. The actual H maps remain constant.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixedIndependentIsoExamples
open CategoryTheory LiteralMixed LiteralMixedEmptyExamples LiteralMixedBoolComparisonMaps
open LiteralMixedPairMinimalExamples

/-- The independently prescribed empty fixed structure of this endpoint-pair example. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.emptyData

/-- The original independently supplied target negations cancel on all native target carriers. -/
private theorem target_false_true : targetNegation false ≫ targetNegation true =
    𝟙 (readTarget oneSortArrow D (model false)) := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  apply (Equiv.cast (right_carrier D boolEndpoint boolEndpoint s)).injective
  change cast (right_carrier D boolEndpoint boolEndpoint s)
    ((targetNegation true).modelHom.hom.onSort s
      ((targetNegation false).modelHom.hom.onSort s x)) =
    cast (right_carrier D boolEndpoint boolEndpoint s) x
  rw [targetNegation_apply, targetNegation_apply, Bool.not_not]

/-- The original target negations also cancel in the other order, independently of any mixed arrow. -/
private theorem target_true_false : targetNegation true ≫ targetNegation false =
    𝟙 (readTarget oneSortArrow D (model true)) := by
  apply FixedModel.Hom.ext
  apply Model.hom_ext
  intro s x
  apply (Equiv.cast (right_carrier D boolEndpoint boolEndpoint s)).injective
  change cast (right_carrier D boolEndpoint boolEndpoint s)
    ((targetNegation false).modelHom.hom.onSort s
      ((targetNegation true).modelHom.hom.onSort s x)) =
    cast (right_carrier D boolEndpoint boolEndpoint s) x
  rw [targetNegation_apply, targetNegation_apply, Bool.not_not]

/-- Independent endpoint identities and negations form an actual comma isomorphism before assembly. -/
def independentCommaIso : (comparisonFunctor oneSortArrow D).obj (model false) ≅
    (comparisonFunctor oneSortArrow D).obj (model true) where
  hom := independentPair false
  inv := independentPair true
  hom_inv_id := by
    apply Comma.hom_ext
    · apply FixedModel.Hom.ext
      apply Model.hom_ext
      intro s x
      rfl
    · exact target_false_true
  inv_hom_id := by
    apply Comma.hom_ext
    · apply FixedModel.Hom.ext
      apply Model.hom_ext
      intro s x
      rfl
    · exact target_true_false

/-- Theorem 7.6 constructs the actual mixed isomorphism solely from independently supplied endpoint arrows. -/
def independentMixedIso : model false ≅ model true :=
  assembleCommaIso oneSortArrow D independentCommaIso

/-- Whole comma-isomorphism readback recovers both independently supplied endpoint pairs. -/
theorem independentMixedIso_readback :
    (comparisonFunctor oneSortArrow D).mapIso independentMixedIso = independentCommaIso :=
  comparisonFunctor_mapIso_assembleCommaIso oneSortArrow D independentCommaIso

/-- Whole forward-arrow readback recovers the original independently supplied identity/negation pair. -/
theorem independentMixedIso_hom_readback :
    (comparisonFunctor oneSortArrow D).map independentMixedIso.hom = independentPair false :=
  comparisonFunctor_map_assembleCommaHom oneSortArrow D (independentPair false)

/-- Whole inverse-arrow readback recovers the separately supplied reverse identity/negation pair. -/
theorem independentMixedIso_inv_readback :
    (comparisonFunctor oneSortArrow D).map independentMixedIso.inv = independentPair true :=
  comparisonFunctor_map_assembleCommaHom oneSortArrow D (independentPair true)

/-- The entire original source endpoint isomorphism is retained by independent assembly. -/
theorem independentMixedIso_source :
    readSourceIso oneSortArrow D independentMixedIso = Comma.leftIso independentCommaIso :=
  readSourceIso_assembleCommaIso oneSortArrow D independentCommaIso

/-- The entire independently supplied target endpoint isomorphism is retained by assembly. -/
theorem independentMixedIso_target :
    readTargetIso oneSortArrow D independentMixedIso = Comma.rightIso independentCommaIso :=
  readTargetIso_assembleCommaIso oneSortArrow D independentCommaIso

/-- Every original source value is fixed by the forward component of the independently assembled isomorphism. -/
theorem independentMixedIso_source_hom_apply (s : Unit)
    (x : (readSource oneSortArrow D (model false)).model.obj.carrier s) :
    (FixedModel.Hom.modelHom (readSourceIso oneSortArrow D independentMixedIso).hom).hom.onSort s x = x := by
  rw [independentMixedIso_source]
  exact sourceIdentity_apply false s x

/-- Every original source value is fixed by the independently supplied inverse component. -/
theorem independentMixedIso_source_inv_apply (s : Unit)
    (x : (readSource oneSortArrow D (model true)).model.obj.carrier s) :
    (FixedModel.Hom.modelHom (readSourceIso oneSortArrow D independentMixedIso).inv).hom.onSort s x = x := by
  rw [independentMixedIso_source]
  exact sourceIdentity_apply true s x

/-- Every native original target value is negated by the assembled forward comparison. -/
theorem independentMixedIso_target_hom_apply (s : Unit)
    (x : (readTarget oneSortArrow D (model false)).model.obj.carrier s) :
    cast (right_carrier D boolEndpoint boolEndpoint s)
      ((FixedModel.Hom.modelHom (readTargetIso oneSortArrow D independentMixedIso).hom).hom.onSort s x) =
      !(cast (right_carrier D boolEndpoint boolEndpoint s) x) := by
  rw [independentMixedIso_target]
  exact targetNegation_apply false s x

/-- Every native original target value is negated by the independently supplied inverse comparison. -/
theorem independentMixedIso_target_inv_apply (s : Unit)
    (x : (readTarget oneSortArrow D (model true)).model.obj.carrier s) :
    cast (right_carrier D boolEndpoint boolEndpoint s)
      ((FixedModel.Hom.modelHom (readTargetIso oneSortArrow D independentMixedIso).inv).hom.onSort s x) =
      !(cast (right_carrier D boolEndpoint boolEndpoint s) x) := by
  rw [independentMixedIso_target]
  exact targetNegation_apply true s x

/-- Whole endpoint-pair readback retains both entire original isomorphisms. -/
theorem independentMixedIso_endpoint_pair :
    (readEndpointIsoPair oneSortArrow D independentMixedIso).val =
      (Comma.leftIso independentCommaIso, Comma.rightIso independentCommaIso) :=
  Prod.ext independentMixedIso_source independentMixedIso_target

/-- The actual added H in either endpoint model is the original constant map on every input. -/
theorem independent_H_constant (c : Bool) (s : VariableSort oneSortTheory)
    (x : (readSource oneSortArrow D (model c)).model.obj.carrier s.val) :
    cast (right_carrier D boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) s.val))
      (readVariableMaps oneSortArrow D (model c) s x) = c :=
  read_map_constant c s x

/-- The original H maps used by the independent isomorphism are noninjective. -/
theorem independent_H_not_injective (c : Bool) : ¬ Function.Injective (raw c variableSort) :=
  LiteralMixedBoolComparisonReadout.raw_not_injective c

/-- The actual interpreted H map is noninjective on the original source carrier in each assembled model. -/
theorem independent_actual_H_not_injective (c : Bool) :
    ¬ Function.Injective (readVariableMaps oneSortArrow D (model c) variableSort) := by
  intro injective
  let x₀ : (readSource oneSortArrow D (model c)).model.obj.carrier variableSort.val :=
    cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm false
  let x₁ : (readSource oneSortArrow D (model c)).model.obj.carrier variableSort.val :=
    cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm true
  have same : x₀ = x₁ := injective (by
    apply (Equiv.cast (right_carrier D boolEndpoint boolEndpoint
      (Theory.sortMap (ClosedFixedTheory.Hom.theoryHom oneSortArrow) variableSort.val))).injective
    simp only [Equiv.cast_apply]
    rw [read_map_constant, read_map_constant])
  have native := congrArg (cast (left_carrier D boolEndpoint boolEndpoint variableSort.val)) same
  change cast (left_carrier D boolEndpoint boolEndpoint variableSort.val)
      (cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm false) =
    cast (left_carrier D boolEndpoint boolEndpoint variableSort.val)
      (cast (left_carrier D boolEndpoint boolEndpoint variableSort.val).symm true) at native
  have impossible : (false : Bool) = true := by
    simpa only [cast_cast, cast_eq] using native
  exact Bool.noConfusion impossible

/-- The same original models reject target identity, so the independent semantic square is substantive. -/
theorem independent_wrong_target_identity_rejected :
    ¬ ∃ g : FixedModel.Hom (model false) (model true),
      ∀ (s : Unit) (x : (readTarget oneSortArrow D (model false)).model.obj.carrier s),
        cast (right_carrier D boolEndpoint boolEndpoint s)
            ((readTargetMap oneSortArrow D g).modelHom.hom.onSort s x) =
          cast (right_carrier D boolEndpoint boolEndpoint s) x :=
  LiteralMixedPairMinimalExamples.wrong_target_identity_rejected

end SHIGURE.SemanticChanges.LiteralMixedIndependentIsoExamples
