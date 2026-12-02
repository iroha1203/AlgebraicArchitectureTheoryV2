import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleExamples

/-! # Fixed-fiber and general-evaluation counterexamples

Numbered Chapter 8 examples and the required positive/negative instances.
-/

universe u v

noncomputable section

namespace SHIGURE.ConstrainedChanges.Examples

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

/-- A concrete category of subsets of `Bool`, with all set maps as
arrows. Its singleton objects are distinct sets, even though isomorphic. -/
abbrev SingletonSetCategory := InducedCategory (Type) (fun s : Set Bool => s)

/-- Name a singleton as a set before viewing it in the induced category;
its inherited object type does not supply set-notation type classes. -/
def singletonSetObject (b : Bool) : SingletonSetCategory := ({b} : Set Bool)

/-- Singleton sets have the indicated bijection, while their actual
set-valued objects remain distinguishable by their elements. -/
private def singletonSetIso (x y : Bool) :
    singletonSetObject x ≅ singletonSetObject y where
  hom := InducedCategory.homMk (fun _ => ⟨y, rfl⟩)
  inv := InducedCategory.homMk (fun _ => ⟨x, rfl⟩)
  hom_inv_id := by
    apply InducedCategory.hom_ext
    funext z
    apply Subtype.ext
    exact z.property.symm
  inv_hom_id := by
    apply InducedCategory.hom_ext
    funext z
    apply Subtype.ext
    exact z.property.symm

/-- The sole old record is the identity on the first of two distinct
but isomorphic objects. -/
def oldSingletonRecord : Discrete PUnit.{1} ⥤ ChangeGroupoid SingletonSetCategory :=
  (Functor.const _).obj (change _ (𝟙 (singletonSetObject false)))

/-- Construction 8.8's counterexample: the endpoint fiber is nonempty
up to its specified isomorphism, but no original record has that endpoint
strictly. This models the identities of `{0}` and `{1}` in sets. -/
theorem original_records_need_not_strictify :
    Nonempty (EndpointFiber (oldSingletonRecord ⋙ source SingletonSetCategory) ⟨singletonSetObject true⟩) ∧
      IsEmpty (StrictEndpointFiber
        (oldSingletonRecord ⋙ source SingletonSetCategory) ⟨singletonSetObject true⟩) := by
  constructor
  · exact ⟨endpointFiberObj _ _ ⟨PUnit.unit⟩
      (Core.isoMk (singletonSetIso false true))⟩
  · refine ⟨fun x => ?_⟩
    obtain ⟨h, _⟩ := x.property
    have hset : singletonSetObject false = singletonSetObject true :=
      congrArg Core.of h
    change ({false} : Set Bool) = {true} at hset
    exact Bool.false_ne_true (Set.singleton_injective hset)

/-- The general-map comparison following Corollary 8.9: lifting to a
two-element set over one evaluation value retains a genuine choice. -/
abbrev TwoEvaluationLifts := CategoricalPullback
  (𝟭 (Discrete PUnit.{1}))
  (Discrete.functor (fun _ : Bool => Discrete.mk PUnit.unit))

/-- A single candidate acquires exactly two distinguishable lifts if
the evaluation condition is a general map instead of an inclusion. -/
theorem twoEvaluationLifts_equiv_bool : Nonempty (TwoEvaluationLifts ≌ Discrete Bool) := by
  let F : TwoEvaluationLifts ⥤ Discrete Bool := CategoricalPullback.π₂ _ _
  letI : F.Full :=
    ⟨fun {x y} f =>
      ⟨⟨eqToHom (Subsingleton.elim _ _), f, Subsingleton.elim _ _⟩, rfl⟩⟩
  letI : F.Faithful :=
    ⟨fun h => CategoricalPullback.hom_ext (Subsingleton.elim _ _) h⟩
  letI : F.EssSurj :=
    ⟨fun y => ⟨⟨⟨PUnit.unit⟩, y, Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩
  letI : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact ⟨F.asEquivalence⟩


/-- A pointwise positive instance of the strict fixed-identification
condition: the actual Part II identity change has identity identification. -/
theorem integer_identity_endpoint_strict :
    StrictEndpointProperty
      (𝟭 (ChangeGroupoid IntegerLineModels)) integerIdentityChange
      (endpointFiberObj (𝟭 _) integerIdentityChange integerIdentityChange
        (Iso.refl integerIdentityChange)) :=
  ⟨rfl, rfl⟩

/-- A pointwise negative instance with the same actual endpoint on both
sides: its chosen negation comparison cannot be equality transport. -/
theorem integer_negation_endpoint_not_strict :
    ¬ StrictEndpointProperty
      (𝟭 (ChangeGroupoid IntegerLineModels)) integerIdentityChange
      (endpointFiberObj (𝟭 _) integerIdentityChange integerIdentityChange
        (asIso integerNegationComparison)) := by
  intro strict
  change ∃ h : integerIdentityChange = integerIdentityChange,
    asIso integerNegationComparison = eqToIso h at strict
  obtain ⟨h, comparison⟩ := strict
  have hcanonical : eqToIso h = Iso.refl integerIdentityChange := by
    have hrefl : h = (rfl : integerIdentityChange = integerIdentityChange) :=
      Subsingleton.elim _ _
    exact congrArg
      (fun e : integerIdentityChange = integerIdentityChange => eqToIso e) hrefl
  exact integerNegationComparison_ne_id
    (congrArg (fun e : integerIdentityChange ≅ integerIdentityChange => e.hom)
      (comparison.trans hcanonical))


end SHIGURE.ConstrainedChanges.Examples
