import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalRecordStrictification
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamilyExamples

/-! # Integer negation and the singleton record under strictification -/

universe u v i j

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

section

variable {C : Type u} [Groupoid.{v} C]

/-- Positive model of the raw transport predicate: every isomorphism in any
groupoid is its own original-record lift for the identity forgetful functor. -/
theorem identity_liftsEndpointIsosAt (a : C) : LiftsEndpointIsosAt (𝟭 C) a := by
  intro c α
  refine ⟨a, rfl, α, ?_⟩
  apply Iso.ext
  change α.hom ≫ 𝟙 a = α.hom
  exact Category.comp_id _

/-- Chapter-shaped positive model: all actual change records lift prescribed
endpoint isomorphisms at either source or target by actual arrow replacement. -/
theorem allChanges_liftsEndpointIsosAt {A : Type i} [Category.{j} A]
    (p : EndpointChoice) (a : ModelGroupoid A) : LiftsEndpointIsosAt (p.functor A) a := by
  intro c α
  let b := endpointFiberObj (p.functor A) a c α
  exact ⟨strictifyChange p a b, strictifyChange_endpoint p a b,
    strictifyChangeIso p a b, strictifyChangeIso_endpoint p a b⟩

end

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
