import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTransport
import Formal.SHIGURE.Part3.SemanticChanges.TensorDeclarationContexts
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDeclarationContexts

/-! # Original fixed native categories and retained-context consumers

The full-subcategory property on fixed data does not change the original
models or maps. Removing that already proved property gives an equivalence
of the actual fiber categories. Native coefficient and context functors
therefore retain the whole original fixed reduct and its identity condition.
-/

universe u v a b

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

variable {C : Type u} {D : Type v} [Category.{a} C] [Category.{b} D]
  {P : ObjectProperty D} (p : C ⥤ P.FullSubcategory) (data : P.FullSubcategory)

/-- Every object of the original fixed fiber retains the same model with the known native property. -/
def withProperty (X : (p ⋙ P.ι).Fiber data.obj) : p.Fiber data :=
  ⟨X.val, ObjectProperty.FullSubcategory.ext X.property⟩

/-- Reading the actual full-subcategory object through its inclusion retains the original fixed fiber. -/
def forgetProperty : p.Fiber data ⥤ (p ⋙ P.ι).Fiber data.obj :=
  transport p (p ⋙ P.ι) (𝟭 C) P.ι rfl data

/-- Every original native fixed map also lifts the identity in the full subcategory of fixed data. -/
private theorem liftIdentityWithProperty {X Y : (p ⋙ P.ι).Fiber data.obj} (f : X ⟶ Y) :
    p.IsHomLift (𝟙 data) f.val := by
  apply IsHomLift.of_commsq p (𝟙 data) f.val
    (withProperty p data X).property (withProperty p data Y).property
  apply ObjectProperty.hom_ext
  have square := (fixes_iff (p ⋙ P.ι) X Y f.val).2 f.property
  simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    ObjectProperty.FullSubcategory.id_hom, Category.comp_id] using square

/-- The original whole native maps construct the inverse property-retaining fiber functor. -/
def withPropertyFunctor : (p ⋙ P.ι).Fiber data.obj ⥤ p.Fiber data where
  obj := withProperty p data
  map f := ⟨f.val, liftIdentityWithProperty p data f⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- Adding and forgetting the already known property returns every original whole fixed object. -/
@[simp] theorem forget_withProperty (X : (p ⋙ P.ι).Fiber data.obj) :
    (forgetProperty p data).obj (withProperty p data X) = X := Subtype.ext rfl

/-- Forgetting and adding the native property returns every original fixed object. -/
@[simp] theorem withProperty_forget (X : p.Fiber data) :
    withProperty p data ((forgetProperty p data).obj X) = X := Subtype.ext rfl

/-- Native properties on shared data preserve exactly the original entire fixed model category. -/
def propertyFiberEquivalence : p.Fiber data ≌ (p ⋙ P.ι).Fiber data.obj where
  functor := forgetProperty p data
  inverse := withPropertyFunctor p data
  unitIso := NatIso.ofComponents (fun X => eqToIso (withProperty_forget p data X).symm) (by
    intro X Y f
    apply Subtype.ext
    change f.val ≫ 𝟙 _ = 𝟙 _ ≫ f.val
    simp only [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun X => eqToIso (forget_withProperty p data X)) (by
    intro X Y f
    apply Subtype.ext
    change f.val ≫ 𝟙 _ = 𝟙 _ ≫ f.val
    simp only [Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    apply Subtype.ext
    change 𝟙 X.val ≫ 𝟙 X.val = 𝟙 X.val
    exact Category.id_comp _

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}

/-- Actual restriction transports every model with the retained shared primitive reduct fixed. -/
def fixedRetainedContextRestriction {U V : Context P} (inside : U ≤ V)
    (names : Subsignature K U.selected.signature) (R : CommAlgCat.{u} k)
    (data : TensorStructure R K) :
    (Context.models (U := U) (V := V) inside R ⋙ fixedReduct (P := U.selected) names R).Fiber data ⥤
      FixedModels (P := U.selected) names R data :=
  NativeFixedReduct.transport
    (Context.models (U := U) (V := V) inside R ⋙ fixedReduct (P := U.selected) names R)
    (fixedReduct (P := U.selected) names R) (Context.models (U := U) (V := V) inside R)
    (𝟭 (TensorStructure R K)) rfl data

/-- Every whole native fixed map is the same retained-context model map. -/
@[simp] theorem fixedRetainedContextRestriction_map {U V : Context P} (inside : U ≤ V)
    (names : Subsignature K U.selected.signature) (R : CommAlgCat.{u} k)
    (data : TensorStructure R K)
    {A B : (Context.models (U := U) (V := V) inside R ⋙
      fixedReduct (P := U.selected) names R).Fiber data} (h : A ⟶ B) :
    ((fixedRetainedContextRestriction (P := P) (U := U) (V := V) inside names R data).map h).val =
      (Context.models (U := U) (V := V) inside R).map h.val := rfl

namespace Specified

variable {P : Presentation k}

/-- The whole original fixed-data category is unchanged by its derived native admissibility. -/
def originalFixedEquivalence (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : AdmissibleDiagrams R K) :
    AdmissibleFixedModels (P := P) names R data ≌ FixedModels (P := P) names R data.obj :=
  NativeFixedReduct.propertyFiberEquivalence (admissibleFixedReduct (P := P) names R) data

/-- Every original fixed native object and map changes coefficients with its full shared domains and values. -/
def originalFixedCoefficientChange (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : AdmissibleDiagrams R K) :
    FixedModels (P := P) names R data.obj ⥤
      FixedModels (P := P) names S ((admissibleDataChange f).obj data).obj :=
  (originalFixedEquivalence (P := P) names R data).inverse ⋙
    fixedCoefficientChange (P := P) names f data ⋙
      (originalFixedEquivalence (P := P) names S ((admissibleDataChange f).obj data)).functor

/-- Original fixed coefficient transport retains the entire native map of the existing coefficient functor. -/
@[simp] theorem originalFixedCoefficientChange_map (names : Subsignature K P.signature)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (data : AdmissibleDiagrams R K)
    {A B : FixedModels (P := P) names R data.obj} (h : A ⟶ B) :
    ((originalFixedCoefficientChange (P := P) names f data).map h).val =
      (coefficientChange P f).map h.val := rfl

/-- A putative original fixed model proves native admissibility of its whole shared domain reduct. -/
theorem originalFixedData_admissible (names : Subsignature K P.signature)
    (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)
    (A : FixedModels (P := P) names R data) : data.AdmitsBaseChange := by
  have h := domain_admits_baseChange (fixedNamesSubstitution (P := P) names R)
    A.val.obj A.val.property.1
  change ((fixedReduct (P := P) names R).obj A.val).AdmitsBaseChange at h
  exact A.property ▸ h

/-- Nonadmissible shared data have no original native fixed model, so no native objects are omitted. -/
theorem originalFixedData_isEmpty (names : Subsignature K P.signature)
    (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)
    (h : ¬ data.AdmitsBaseChange) : IsEmpty (FixedModels (P := P) names R data) :=
  ⟨fun A => h (originalFixedData_admissible (P := P) names R data A)⟩

/-- Native restriction transports the whole retained shared relation, domain and value data. -/
def fixedRetainedContextRestriction {U V : Context P} (inside : U ≤ V)
    (names : Subsignature K U.selected.signature) (R : CommAlgCat.{u} k)
    (data : TensorDomainStructure.Diagrams R K) :
    (Context.models (U := U) (V := V) inside R ⋙ fixedReduct (P := U.selected) names R).Fiber data ⥤
      FixedModels (P := U.selected) names R data :=
  NativeFixedReduct.transport
    (Context.models (U := U) (V := V) inside R ⋙ fixedReduct (P := U.selected) names R)
    (fixedReduct (P := U.selected) names R) (Context.models (U := U) (V := V) inside R)
    (𝟭 (TensorDomainStructure.Diagrams R K)) rfl data

/-- Every original fixed native diagram map restricts without altering its retained components. -/
@[simp] theorem fixedRetainedContextRestriction_map {U V : Context P} (inside : U ≤ V)
    (names : Subsignature K U.selected.signature) (R : CommAlgCat.{u} k)
    (data : TensorDomainStructure.Diagrams R K)
    {A B : (Context.models (U := U) (V := V) inside R ⋙
      fixedReduct (P := U.selected) names R).Fiber data} (h : A ⟶ B) :
    ((fixedRetainedContextRestriction (P := P) (U := U) (V := V) inside names R data).map h).val =
      (Context.models (U := U) (V := V) inside R).map h.val := rfl

end Specified
end SHIGURE.SemanticChanges.TensorTheory
