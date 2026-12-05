import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointIsoReadout
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedBoolComparisonReadout
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonModelExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedReadback

/-! # Endpoint functors on actual independent comparison models

Construction 7.5 reads the constant-Bool comparison isomorphism as source
identity and independent target negation, even though H is noninjective.
Theorem 7.6's endpoint functors also recover the complete original fixed
models of the proper-partial-domain and independent-observation example.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples

open CategoryTheory LiteralMixed LiteralMixedEmptyExamples LiteralMixedBoolComparisonMaps

/-- The prescribed fixed structure of the constant-Bool mixed models. -/
private abbrev D := ClosedFixedTheoryEmptyExamples.emptyData

/-- The source isomorphism of the actual Bool comparison acts as identity at every original point. -/
theorem source_iso_hom_identity (s : Unit)
    (x : (readSource oneSortArrow D (model false)).model.obj.carrier s) :
    (FixedModel.Hom.modelHom (readSourceIso oneSortArrow D comparisonIso).hom).hom.onSort s x = x :=
  LiteralMixedBoolComparisonReadout.source_map_identity false s x

/-- The inverse source isomorphism is also identity at every original point. -/
theorem source_iso_inv_identity (s : Unit)
    (x : (readSource oneSortArrow D (model true)).model.obj.carrier s) :
    (FixedModel.Hom.modelHom (readSourceIso oneSortArrow D comparisonIso).inv).hom.onSort s x = x :=
  LiteralMixedBoolComparisonReadout.source_map_identity true s x

/-- The target isomorphism of the actual comparison acts as Bool negation on the independent target. -/
theorem target_iso_hom_negation (s : Unit)
    (x : (readTarget oneSortArrow D (model false)).model.obj.carrier s) :
    cast (right_carrier D boolEndpoint boolEndpoint s)
        ((FixedModel.Hom.modelHom (readTargetIso oneSortArrow D comparisonIso).hom).hom.onSort s x) =
      !(cast (right_carrier D boolEndpoint boolEndpoint s) x) :=
  LiteralMixedBoolComparisonReadout.target_map_negation false s x

/-- The inverse target isomorphism retains the original target negation on every point. -/
theorem target_iso_inv_negation (s : Unit)
    (x : (readTarget oneSortArrow D (model true)).model.obj.carrier s) :
    cast (right_carrier D boolEndpoint boolEndpoint s)
        ((FixedModel.Hom.modelHom (readTargetIso oneSortArrow D comparisonIso).inv).hom.onSort s x) =
      !(cast (right_carrier D boolEndpoint boolEndpoint s) x) :=
  LiteralMixedBoolComparisonReadout.target_map_negation true s x

/-- A concrete original target point witnesses the nontriviality of the read comparison. -/
theorem target_iso_false_to_true :
    cast (right_carrier D boolEndpoint boolEndpoint ())
        ((FixedModel.Hom.modelHom (readTargetIso oneSortArrow D comparisonIso).hom).hom.onSort ()
          (cast (right_carrier D boolEndpoint boolEndpoint ()).symm false)) = true := by
  rw [target_iso_hom_negation]
  simp only [cast_cast, cast_eq, Bool.not_false]

/-- The actual forward/inverse comparison composition is preserved as a whole original source fixed arrow. -/
theorem source_functor_comparison_roundtrip :
    (readSourceFunctor oneSortArrow D).map (comparisonIso.hom ≫ comparisonIso.inv) =
      (readSourceIso oneSortArrow D comparisonIso).hom ≫
        (readSourceIso oneSortArrow D comparisonIso).inv :=
  (readSourceFunctor oneSortArrow D).map_comp comparisonIso.hom comparisonIso.inv

/-- The actual forward/inverse comparison composition is independently preserved as a whole target fixed arrow. -/
theorem target_functor_comparison_roundtrip :
    (readTargetFunctor oneSortArrow D).map (comparisonIso.hom ≫ comparisonIso.inv) =
      (readTargetIso oneSortArrow D comparisonIso).hom ≫
        (readTargetIso oneSortArrow D comparisonIso).inv :=
  (readTargetFunctor oneSortArrow D).map_comp comparisonIso.hom comparisonIso.inv

/-- The source comparison and its inverse cancel in the original fixed-model category. -/
theorem source_iso_hom_inv_id :
    (readSourceIso oneSortArrow D comparisonIso).hom ≫
        (readSourceIso oneSortArrow D comparisonIso).inv =
      𝟙 (readSource oneSortArrow D (model false)) :=
  (readSourceIso oneSortArrow D comparisonIso).hom_inv_id

/-- Independent target negation and its inverse cancel as whole original fixed arrows. -/
theorem target_iso_hom_inv_id :
    (readTargetIso oneSortArrow D comparisonIso).hom ≫
        (readTargetIso oneSortArrow D comparisonIso).inv =
      𝟙 (readTarget oneSortArrow D (model false)) :=
  (readTargetIso oneSortArrow D comparisonIso).hom_inv_id

/-- The prescribed fixed Bool data of the proper-partial-domain and observation example. -/
private abbrev partialD := NameOnlyBasicExamples.fixedData

/-- The endpoint functor recovers the whole independently given source, including its proper partial domain. -/
theorem partial_source_functor_obj :
    (readSourceFunctor LiteralMixedLawExamples.arrow partialD).obj
        LiteralMixedComparisonModelExamples.fixedModel = LiteralMixedPartialExamples.source :=
  readSource_assemble LiteralMixedLawExamples.arrow partialD LiteralMixedPartialExamples.source
    (LiteralMixedPartialExamples.target true false id) (LiteralMixedPartialExamples.rawH true false id)
    LiteralMixedComparisonModelExamples.canonical_preserves

/-- The endpoint functor independently recovers the entire original target and its observation interpretation. -/
theorem partial_target_functor_obj :
    (readTargetFunctor LiteralMixedLawExamples.arrow partialD).obj
        LiteralMixedComparisonModelExamples.fixedModel = LiteralMixedPartialExamples.target true false id :=
  readTarget_assemble LiteralMixedLawExamples.arrow partialD LiteralMixedPartialExamples.source
    (LiteralMixedPartialExamples.target true false id) (LiteralMixedPartialExamples.rawH true false id)
    LiteralMixedComparisonModelExamples.canonical_preserves

/-- Identity preservation is instantiated on the actual original proper-partial-domain mixed model. -/
theorem partial_source_functor_map_id :
    (readSourceFunctor LiteralMixedLawExamples.arrow partialD).map
        (𝟙 LiteralMixedComparisonModelExamples.fixedModel) =
      𝟙 ((readSourceFunctor LiteralMixedLawExamples.arrow partialD).obj
        LiteralMixedComparisonModelExamples.fixedModel) :=
  (readSourceFunctor LiteralMixedLawExamples.arrow partialD).map_id _

/-- Target identity preservation is independently instantiated on the actual partial-quantity and observation model. -/
theorem partial_target_functor_map_id :
    (readTargetFunctor LiteralMixedLawExamples.arrow partialD).map
        (𝟙 LiteralMixedComparisonModelExamples.fixedModel) =
      𝟙 ((readTargetFunctor LiteralMixedLawExamples.arrow partialD).obj
        LiteralMixedComparisonModelExamples.fixedModel) :=
  (readTargetFunctor LiteralMixedLawExamples.arrow partialD).map_id _

end SHIGURE.SemanticChanges.LiteralMixedEndpointFunctorExamples
