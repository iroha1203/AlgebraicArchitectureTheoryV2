import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamilyExamples

/-! # Strictification inside the original admissible records

The optional case following Corollary 8.9 transports the original record and
its witnesses along the specified endpoint isomorphism. Its primitive local
lifting condition gives essential surjectivity of the full strict subgroupoid.

## Implementation notes

The hypothesis asks only for one original-record comparison over each specified
endpoint isomorphism. The inclusion and its conditional equivalence are derived
from this hypothesis. Keeping the original groupoid as the source retains its
record comparisons and witnesses, whereas expansion is used by the general case.
-/

universe u v w z s i j

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

variable {C : Type u} [Groupoid.{v} C] {M : Type w} [Category.{z} M]

/-- The original-record transport hypothesis in the paragraph following
Corollary 8.9: lift each specified endpoint isomorphism by an original-record
comparison, with the exact prescribed endpoint component. -/
def LiftsEndpointIsosAt (F : C ⥤ M) (a : M) : Prop :=
  ∀ (c : C) (α : F.obj c ≅ a), ∃ (d : C) (h : F.obj d = a) (γ : c ≅ d),
    F.mapIso γ ≪≫ eqToIso h = α

/-- API for the optional original-record case of Corollary 8.9: the primitive
lift supplies an actual isomorphism to a strict object in the original fiber. -/
theorem originalStrictInclusion_essSurj (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) : (StrictEndpointProperty F a).ι.EssSurj := by
  refine ⟨fun x => ?_⟩
  obtain ⟨d, h, γ, hγ⟩ := lift x.fst x.iso
  let y : StrictEndpointFiber F a := ⟨⟨d, x.snd, eqToIso h⟩, h, rfl⟩
  refine ⟨y, ⟨(CategoricalPullback.mkIso (x := x)
    (y := (StrictEndpointProperty F a).ι.obj y) γ (Iso.refl _) ?_).symm⟩⟩
  simpa using congrArg Iso.hom hγ

/-- The optional original-record strict presentation in Chapter 8 is an
actual equivalence: fullness and faithfulness come from the full subgroupoid,
and essential surjectivity is constructed from the raw local endpoint lift. -/
theorem originalStrictInclusion_isEquivalence (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) : (StrictEndpointProperty F a).ι.IsEquivalence := by
  letI := originalStrictInclusion_essSurj F a lift
  exact {}

/-- The constructed original-record equivalence of the optional case after
Corollary 8.9, with the literal full-subgroupoid inclusion as forward functor. -/
def originalStrictEndpointEquivalence (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) : StrictEndpointFiber F a ≌ EndpointFiber F a := by
  letI := originalStrictInclusion_isEquivalence F a lift
  exact (StrictEndpointProperty F a).ι.asEquivalence

/-- API for the original-record equivalence: its comparison map keeps the
original record comparison and all witness data that this comparison carries. -/
@[simp] theorem originalStrictEndpointEquivalence_map_fst (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) {x y : StrictEndpointFiber F a} (f : x ⟶ y) :
    ((originalStrictEndpointEquivalence F a lift).functor.map f).fst = f.hom.fst := rfl

/-- The optional strict presentation pulls back the actual identification-aware
evaluation of Construction 8.8 and retains every allowed subset witness. -/
def originalStrictConditionalEquivalence (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) {E : Type s}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E) :
    EvaluatedFiber ((StrictEndpointProperty F a).ι ⋙ evaluation) V ≌
      EvaluatedFiber evaluation V :=
  evaluatedPresentation (originalStrictEndpointEquivalence F a lift) evaluation V

/-- API for the conditional original-record presentation: the forward map
reads exactly the original strict record, including its original witnesses. -/
@[simp] theorem originalStrictConditionalEquivalence_obj_record (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) {E : Type s}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)
    (x : EvaluatedFiber ((StrictEndpointProperty F a).ι ⋙ evaluation) V) :
    ((originalStrictConditionalEquivalence F a lift evaluation V).functor.obj x).fst.fst =
      x.fst.obj.fst := rfl

/-- API for the conditional original-record presentation: evaluation uses
exactly the same chosen endpoint identification in the actual endpoint fiber. -/
@[simp] theorem originalStrictConditionalEquivalence_obj_identification (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) {E : Type s}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)
    (x : EvaluatedFiber ((StrictEndpointProperty F a).ι ⋙ evaluation) V) :
    ((originalStrictConditionalEquivalence F a lift evaluation V).functor.obj x).fst.iso =
      x.fst.obj.iso := rfl

/-- API for the conditional original-record presentation: the selected value
and its membership witness in the subset are the same subtype object. -/
@[simp] theorem originalStrictConditionalEquivalence_obj_witness (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) {E : Type s}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)
    (x : EvaluatedFiber ((StrictEndpointProperty F a).ι ⋙ evaluation) V) :
    ((originalStrictConditionalEquivalence F a lift evaluation V).functor.obj x).snd =
      x.snd := rfl

/-- API for the conditional original-record presentation: its actual forward
map on comparisons is the original-record comparison, without quotienting it. -/
@[simp] theorem originalStrictConditionalEquivalence_map_record (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) {E : Type s}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)
    {x y : EvaluatedFiber ((StrictEndpointProperty F a).ι ⋙ evaluation) V} (f : x ⟶ y) :
    ((originalStrictConditionalEquivalence F a lift evaluation V).functor.map f).fst.fst =
      f.fst.hom.fst := rfl

/-- Corollary 8.9's optional original-record case recovers all conditional
comparisons uniquely, in addition to preserving their record projection. -/
theorem originalStrictConditionalEquivalence_allComparisons (F : C ⥤ M) (a : M)
    (lift : LiftsEndpointIsosAt F a) {E : Type s}
    (evaluation : EndpointFiber F a ⥤ Discrete E) (V : Set E)
    (x y : EvaluatedFiber ((StrictEndpointProperty F a).ι ⋙ evaluation) V) :
    Function.Bijective (fun f : x ⟶ y =>
      (originalStrictConditionalEquivalence F a lift evaluation V).functor.map f) := by
  let e := originalStrictConditionalEquivalence F a lift evaluation V
  exact ⟨e.functor.map_injective, e.functor.map_surjective⟩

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
