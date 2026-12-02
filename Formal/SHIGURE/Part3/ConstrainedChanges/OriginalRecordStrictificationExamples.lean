import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalRecordStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamilyExamples

/-! # Integer negation and the singleton record under strictification -/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

namespace Examples

/-- The identity-functor positive model lifts the actual nonidentity integer
negation comparison of Chapter 8, whose fixed identification is not strict. -/
theorem integer_negation_has_original_record_lift :
    ∃ (d : ChangeGroupoid IntegerLineModels) (h : d = integerIdentityChange)
      (γ : integerIdentityChange ≅ d),
      (𝟭 (ChangeGroupoid IntegerLineModels)).mapIso γ ≪≫ eqToIso h =
        asIso integerNegationComparison :=
  identity_liftsEndpointIsosAt integerIdentityChange integerIdentityChange
    (asIso integerNegationComparison)

/-- The original singleton-record counterexample from Chapter 8 fails the raw
lifting hypothesis: an inhabited endpoint fiber has an empty strict subgroupoid.
Together with `allChanges_liftsEndpointIsosAt`, this distinguishes retaining only
one singleton identity from allowing all actual change records. -/
theorem oldSingletonRecord_not_liftsEndpointIsosAt :
    ¬ LiftsEndpointIsosAt (oldSingletonRecord ⋙ source SingletonSetCategory)
      ⟨singletonSetObject true⟩ := by
  intro lift
  letI := originalStrictInclusion_essSurj _ _ lift
  obtain ⟨x⟩ := original_records_need_not_strictify.1
  obtain ⟨y, _⟩ := Functor.EssSurj.mem_essImage
    (F := (StrictEndpointProperty
      (oldSingletonRecord ⋙ source SingletonSetCategory) ⟨singletonSetObject true⟩).ι) x
  exact original_records_need_not_strictify.2.false y

end Examples

end SHIGURE.ConstrainedChanges
