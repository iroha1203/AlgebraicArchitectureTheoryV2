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

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory
universe uTR vTR uWC vWC uWB vWB uWD vWD uJL vJL uJR vJR

/-- Generic identity conjugation, before any native object or model is instantiated. -/
theorem identityConjugation
    {D : Type uTR} [Category.{vTR} D] {a b : D} (arrow : a ⟶ b) :
    𝟙 a ≫ arrow ≫ 𝟙 b = arrow :=
  (CategoryTheory.Category.id_comp (arrow ≫ 𝟙 b)).trans
    (CategoryTheory.Category.comp_id arrow)

/-- The direct strict-fiber right functor is generated with all categories,
W, p, fixed data, native objects, and native arrows still free variables. -/
def nativeFiberFunctor
    {C : Type uWC} [Category.{vWC} C]
    {B : Type uWB} [Category.{vWB} B]
    {D : Type uWD} [Category.{vWD} D]
    (W : C ⥤ D) (p : C ⥤ B) (s : B) : p.Fiber s ⥤ D where
  obj X := W.obj X.val
  map H := W.map H.val
  map_id X := W.map_id X.val
  map_comp H K := W.map_comp H.val K.val

/-- Before native substitution, the whole functor is exactly the original
strict-fiber inclusion followed by W, including every map and functor law. -/
theorem nativeFiberFunctor_eq
    {C : Type uWC} [Category.{vWC} C]
    {B : Type uWB} [Category.{vWB} B]
    {D : Type uWD} [Category.{vWD} D]
    (W : C ⥤ D) (p : C ⥤ B) (s : B) :
    nativeFiberFunctor W p s = (Functor.Fiber.fiberInclusion : p.Fiber s ⥤ C) ⋙ W := rfl

/-- The whole equality supplies the original right composition's natural
isomorphism before any actual native arrow is instantiated. -/
def nativeFiberFunctor_iso
    {C : Type uWC} [Category.{vWC} C]
    {B : Type uWB} [Category.{vWB} B]
    {D : Type uWD} [Category.{vWD} D]
    (W : C ⥤ D) (p : C ⥤ B) (s : B) :
    nativeFiberFunctor W p s ≅ (Functor.Fiber.fiberInclusion : p.Fiber s ⥤ C) ⋙ W :=
  eqToIso (nativeFiberFunctor_eq W p s)

/-- Generic naturality is proved before any native functor/model/H is supplied;
the actual call supplies only existing all-object/all-map readouts. -/
def readoutIso
    {C : Type uJL} [Category.{vJL} C] {D : Type uJR} [Category.{vJR} D]
    (L R : C ⥤ D) (objects : ∀ X, L.obj X = R.obj X)
    (maps : ∀ (X Y : C) (H : X ⟶ Y), HEq (L.map H) (R.map H)) : L ≅ R :=
  NatIso.ofComponents (fun X => eqToIso (objects X)) (by
    intro X Y H
    refine (comp_eqToHom_iff (objects Y) _ _).2 ?_
    simpa only [Category.assoc] using
      (conj_eqToHom_iff_heq (L.map H) (R.map H) (objects X) (objects Y)).2 (maps X Y H))

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory TensorRealization
open scoped TensorProduct

variable {k : Type u} [CommRing k] {P : Presentation k} {K : Signature.{u}}

/-- Setting 7.1 tensor helper. Heterogeneous equality compares a transported sort map with the
identity while its two carrier types still differ. -/
private theorem tensor_eq_to_hom_on_sort_heq {R : Type u} [CommRing R]
    {X Y : TensorStructure R K} (h : X = Y) (s : K.SortType) :
    HEq ((eqToHom h).onSort s)
      (LinearMap.id : X.carrier s →ₗ[R] X.carrier s) := by
  cases h
  rfl

/-- Theorem 7.6 fixed unit square. The model's prescribed reduct equality aligns the scalar unit on
the model with the one on shared data. -/
theorem fixed_coefficient_unit_reduct_square
    (names : Subsignature K P.signature) (R : CommAlgCat.{u} k)
    (data : TensorStructure R K) (A : FixedModels (P := P) names R data) :
    (fixedReduct (P := P) names R).map ((modelScalarUnit P R).hom.app A.val) ≫
        eqToHom A.property =
      eqToHom (((fixedCoefficientChange (P := P) names (𝟙 R) data).obj A).property) ≫
        (fixedDataUnit R data).hom := by
  letI := (𝟙 R : R ⟶ R).hom.toRingHom.toAlgebra
  rcases A with ⟨A, rfl⟩
  let data₀ := (fixedReduct (P := P) names R).obj A
  let A₀ : FixedModels (P := P) names R data₀ := ⟨A, rfl⟩
  let changed := (fixedCoefficientChange (P := P) names (𝟙 R) data₀).obj A₀
  have hchanged := changed.property
  simp only [eqToHom_refl, Category.comp_id]
  apply TensorStructure.Hom.ext
  funext s
  have castIdentity := eq_of_heq (tensor_eq_to_hom_on_sort_heq hchanged s)
  change (scalarUnit (k := R) (M := A.obj.carrier (names.val.onSort s))).toLinearMap =
    (scalarUnit (k := R) (M := A.obj.carrier (names.val.onSort s))).toLinearMap.comp
      ((eqToHom hchanged).onSort s)
  rw [castIdentity, LinearMap.comp_id]

/-- 元のnative scalar towerは、iterated/direct両propertyを使って元dataのtowerと可換する。 -/
theorem fixed_coefficient_tower_reduct_square
    (names : Subsignature K P.signature)
    {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (data : TensorStructure R K) (A : FixedModels (P := P) names R data) :
    let Af := (fixedCoefficientChange (P := P) names f data).obj A
    let Afg := (fixedCoefficientChange (P := P) names g ((fixedDataChange f).obj data)).obj Af
    let Adirect := (fixedCoefficientChange (P := P) names (f ≫ g) data).obj A
    (fixedReduct (P := P) names T).map ((modelScalarTower P f g).hom.app A.val) ≫
        eqToHom Adirect.property =
      eqToHom Afg.property ≫ (fixedDataComposition f g data).hom := by
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := (f ≫ g).hom.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  dsimp only
  rcases A with ⟨A, rfl⟩
  let data₀ := (fixedReduct (P := P) names R).obj A
  let A₀ : FixedModels (P := P) names R data₀ := ⟨A, rfl⟩
  let Af := (fixedCoefficientChange (P := P) names f data₀).obj A₀
  let Afg := (fixedCoefficientChange (P := P) names g ((fixedDataChange f).obj data₀)).obj Af
  let Adirect := (fixedCoefficientChange (P := P) names (f ≫ g) data₀).obj A₀
  have hiterated := Afg.property
  have hdirect := Adirect.property
  apply TensorStructure.Hom.ext
  funext s
  have castIterated := eq_of_heq (tensor_eq_to_hom_on_sort_heq hiterated s)
  have castDirect := eq_of_heq (tensor_eq_to_hom_on_sort_heq hdirect s)
  let tower := (scalarTower (k := R) (R := S) (S := T)
    (M := A.obj.carrier (names.val.onSort s))).toLinearMap
  change ((eqToHom hdirect).onSort s).comp tower =
    tower.comp ((eqToHom hiterated).onSort s)
  rw [castDirect, castIterated, LinearMap.id_comp, LinearMap.comp_id]

end SHIGURE.SemanticChanges.TensorTheory
