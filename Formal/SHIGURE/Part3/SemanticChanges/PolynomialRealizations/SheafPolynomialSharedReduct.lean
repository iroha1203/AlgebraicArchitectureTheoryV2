import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily
import Formal.SHIGURE.Part1.NameOnlyModelReadout
import Mathlib.CategoryTheory.InducedCategory

/-! # The original named reduct of a degree-free polynomial model

## Implementation notes

The named shared structure in Construction 7.5 consists of the original
carriers and primitive operations. The induced category reuses the existing
degree-free model Hom. Over the empty scheme distinct rank labels can describe
the same carrier, so keeping a chosen label in shared equality would impose
an additional fixed-data condition.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory LocallyFreePolynomialModels

/-- Construction 7.5 polynomial reduct helper. Dropping the Laws retains the empty relation alphabet
needed to read the shared structure as a polynomial model. -/
local instance emptyTheoryRelIsEmpty (S : Signature.{u}) [IsEmpty S.Rel] :
    IsEmpty S.emptyTheory.signature.Rel :=
  show IsEmpty S.Rel from inferInstance

/-- Changing the law set preserves the partial-operation names. -/
local instance emptyTheoryPartialIsEmpty (S : Signature.{u}) [IsEmpty S.Partial] :
    IsEmpty S.emptyTheory.signature.Partial :=
  show IsEmpty S.Partial from inferInstance

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X Y Z : Scheme.{u}}

/-- Use the shared primitive signature to read the fixed values. -/
private abbrev sharedTheory (K : Signature.{u}) [IsEmpty K.Rel] [IsEmpty K.Partial] :
    PolynomialTheory.{u} :=
  ⟨K.emptyTheory, inferInstance, inferInstance⟩

/-- Use the ambient theory arrow carried by the designated names. -/
private abbrev namedArrow {T : PolynomialTheory.{u}} (names : SignatureNames K T.obj.signature) :
    sharedTheory K ⟶ T :=
  ObjectProperty.homMk names.ambientHom

/-- The whole shared structure with finite local freeness at each sort. -/
private abbrev UnlabelledStructure (X : Scheme.{u}) (K : Signature.{u})
    [IsEmpty K.Rel] [IsEmpty K.Partial] :=
  {A : SheafPolynomialStructure X K // ∀ s, ∃ n, SchemeDescent.IsFiniteLocallyFreeOfRank (A.carrier s) n}

/-- Choose rank witnesses to reuse the original model Hom. -/
private def rankRepresentative (X : Scheme.{u}) (K : Signature.{u})
    [IsEmpty K.Rel] [IsEmpty K.Partial] (A : UnlabelledStructure X K) :
    LocallyFreePolynomialModels X K.emptyTheory :=
  ⟨fun s => (A.property s).choose, A.val, (fun s => (A.property s).choose_spec),
    fun _ _ name => PEmpty.elim name⟩

/-- The shared object fixes its primitive structure. Each sheaf map uses the
existing original Hom; chosen rank labels do not enter shared object equality. -/
abbrev SharedModels (X : Scheme.{u}) (K : Signature.{u}) [IsEmpty K.Rel] [IsEmpty K.Partial] :=
  InducedCategory (LocallyFreePolynomialModels X K.emptyTheory) (rankRepresentative X K)

/-- The unlabelled shared data retains the entire original sheaf structure. -/
abbrev SharedModels.str (A : SharedModels X K) : SheafPolynomialStructure X K :=
  (show UnlabelledStructure X K from A).val

/-- Construct the fixed shared model from its original structure and finite
local freeness witnesses. The input structure determines the shared object. -/
def SharedModels.ofStructure (A : SheafPolynomialStructure X K)
    (locallyFree : ∀ s, ∃ n, SchemeDescent.IsFiniteLocallyFreeOfRank (A.carrier s) n) :
    SharedModels X K :=
  ⟨A, locallyFree⟩

/-- Equality of original primitive structures gives equality of shared models. -/
@[ext] theorem SharedModels.ext {A B : SharedModels X K} (same : A.str = B.str) : A = B :=
  Subtype.ext same

/-- Retain each original shared operation and map component in the induced category. -/
private def forgetRankLabels : LocallyFreePolynomialModels X K.emptyTheory ⥤ SharedModels X K where
  obj A := ⟨A.str, fun s => ⟨A.1 s, A.2.property.1 s⟩⟩
  map H := InducedCategory.homMk ⟨H.onSort, H.total_comm, H.quantity_comm⟩
  map_id _ := InducedCategory.hom_ext (LocallyFreePolynomialModels.Hom.ext rfl)
  map_comp _ _ := InducedCategory.hom_ext (LocallyFreePolynomialModels.Hom.ext rfl)

/-- Equality of the original maps at every shared sort determines the whole shared map. -/
@[ext] theorem SharedModels.hom_ext {A B : SharedModels X K} {H L : A ⟶ B}
    (same : ∀ s, H.hom.onSort s = L.hom.onSort s) : H = L :=
  InducedCategory.hom_ext (LocallyFreePolynomialModels.Hom.ext (funext same))

/-- Arbitrary scheme pullback of the entire rank-unlabelled shared model. -/
def SharedModels.pullback (f : Y ⟶ X) : SharedModels X K ⥤ SharedModels Y K where
  obj A := (forgetRankLabels (K := K)).obj ((rankRepresentative X K A).pullback f)
  map H := InducedCategory.homMk
    ⟨(H.hom.pullback f).onSort, (H.hom.pullback f).total_comm, (H.hom.pullback f).quantity_comm⟩
  map_id A := SharedModels.hom_ext fun s => (Scheme.Modules.pullback f).map_id (A.str.carrier s)
  map_comp H L := SharedModels.hom_ext fun s =>
    (Scheme.Modules.pullback f).map_comp (H.hom.onSort s) (L.hom.onSort s)

/-- The pullback retains the original shared carriers and primitive operations on all test schemes. -/
@[simp] theorem SharedModels.pullback_obj_str (f : Y ⟶ X) (A : SharedModels X K) :
    ((SharedModels.pullback f).obj A).str = A.str.pullback f := rfl

/-- Shared maps pull back by the original module-sheaf pullback at each sort. -/
@[simp] theorem SharedModels.pullback_map_onSort (f : Y ⟶ X) {A B : SharedModels X K}
    (H : A ⟶ B) (s : K.SortType) :
    ((SharedModels.pullback f).map H).hom.onSort s =
      (Scheme.Modules.pullback f).map (H.hom.onSort s) := rfl

/-- Forgetting the rank label before or after pullback gives the same entire shared functor. -/
private theorem forgetRankLabels_pullback (f : Y ⟶ X) :
    forgetRankLabels (K := K) ⋙ SharedModels.pullback f =
      pullbackFunctor (T := K.emptyTheory) f ⋙ forgetRankLabels := by
  refine Functor.hext (fun _ => rfl) ?_
  intro A B H
  exact heq_of_eq (SharedModels.hom_ext fun _ => rfl)

/-- The identity comparison is the original module pullback unit on all shared sorts. -/
def SharedModels.pullbackId (X : Scheme.{u}) :
    SharedModels.pullback (K := K) (𝟙 X) ≅ 𝟭 (SharedModels X K) :=
  NatIso.ofComponents
    (fun A => (forgetRankLabels (K := K)).mapIso ((rankRepresentative X K A).pullbackIdIso))
    (by
      intro A B H
      exact SharedModels.hom_ext fun s => (Scheme.Modules.pullbackId X).hom.naturality (H.hom.onSort s))

/-- The tower comparison retains the original module pullback compositor on all shared sorts. -/
def SharedModels.pullbackComp (f : Y ⟶ X) (g : Z ⟶ Y) :
    SharedModels.pullback (K := K) f ⋙ SharedModels.pullback g ≅
      SharedModels.pullback (g ≫ f) :=
  NatIso.ofComponents
    (fun A => by
      let M := rankRepresentative X K A
      change (forgetRankLabels (K := K)).obj (LocallyFreePolynomialModels.pullback g (M.pullback f)) ≅
        (forgetRankLabels (K := K)).obj (M.pullback (g ≫ f))
      exact (forgetRankLabels (K := K)).mapIso (pullbackCompIso f g M))
    (by
      intro A B H
      exact SharedModels.hom_ext fun s =>
        (Scheme.Modules.pullbackComp g f).hom.naturality (H.hom.onSort s))

/-- Read the original native shared unit at every sort. -/
@[simp] theorem SharedModels.pullbackId_hom_onSort (A : SharedModels X K) (s : K.SortType) :
    ((SharedModels.pullbackId X).hom.app A).hom.onSort s =
      (Scheme.Modules.pullbackId X).hom.app (A.str.carrier s) := rfl

/-- Read the original native shared tower at every sort. -/
@[simp] theorem SharedModels.pullbackComp_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : SharedModels X K) (s : K.SortType) :
    ((SharedModels.pullbackComp f g).hom.app A).hom.onSort s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) := rfl

/-- An equality of shared models transports by the original carrier equality. -/
theorem SharedModels.eqToHom_onSort {A B : SharedModels X K} (same : A = B) (s : K.SortType) :
    (eqToHom same).hom.onSort s =
      eqToHom (congrArg (fun M : SharedModels X K => M.str.carrier s) same) := by
  cases same
  rfl

/-- The entire original degree-free sheaf structure on the shared named vocabulary. -/
def namedReduct {T : PolynomialTheory.{u}} (names : SignatureNames K T.obj.signature) :
    LocallyFreePolynomialModels X T.obj ⥤ SharedModels X K :=
  LocallyFreePolynomialModels.PolynomialTheory.modelPullback (namedArrow names) ⋙ forgetRankLabels

/-- Pullback commutes with the complete named reduct on all models and all maps. -/
theorem namedCoefficientSquare {T : PolynomialTheory.{u}} (names : SignatureNames K T.obj.signature)
    (f : Y ⟶ X) :
    namedReduct (X := X) (T := T) names ⋙ SharedModels.pullback f =
      pullbackFunctor f ⋙ namedReduct (T := T) names := by
  letI : IsEmpty T.obj.signature.Rel := T.property.1
  letI : IsEmpty T.obj.signature.Partial := T.property.2
  have square := congrArg Cat.Hom.toFunctor (schemeRows.square f.op (namedArrow names).op)
  unfold namedReduct
  rw [Functor.assoc, forgetRankLabels_pullback, ← Functor.assoc]
  exact (congrArg (fun L => L ⋙ forgetRankLabels) square).trans (Functor.assoc _ _ _)

/-- Each test sees the whole shared primitive structure with the original names. -/
theorem namedReduct_structure {T : PolynomialTheory.{u}} (names : SignatureNames K T.obj.signature)
    (A : LocallyFreePolynomialModels X T.obj) (Y : Scheme.{u}) (g : Y ⟶ X) :
    ((namedReduct (T := T) names).obj A).str.toStructure Y g = names.restrict (A.toModel Y g).obj := by
  change ((A.interpretationPullback names.toInterpretation).toModel Y g).obj = _
  rw [interpretationPullback_toModel]
  exact names.toInterpretation_pullback_obj_restrict (A.toModel Y g)

/-- Simplify a map of the shared reduct to the original module-sheaf map
at the named sort. The normal form is the original map component. -/
@[simp] theorem namedReduct_map_onSort {T : PolynomialTheory.{u}} (names : SignatureNames K T.obj.signature)
    {A B : LocallyFreePolynomialModels X T.obj} (H : A ⟶ B) (s : K.SortType) :
    ((namedReduct (T := T) names).map H).hom.onSort s = H.onSort (names.onSort s) := rfl

/-- The fixed-name triangle determines the whole native reduct on objects and maps. -/
theorem namedPullbackSquare {S T : PolynomialTheory.{u}} (f : S ⟶ T)
    (left : SignatureNames K S.obj.signature) (right : SignatureNames K T.obj.signature)
    (triangle : left.ambientHom ≫ f.hom = right.ambientHom) :
    LocallyFreePolynomialModels.PolynomialTheory.modelPullback (X := X) f ⋙ namedReduct left =
      namedReduct right := by
  have same : namedArrow left ≫ f = namedArrow right := ObjectProperty.hom_ext _ triangle
  unfold namedReduct
  rw [← Functor.assoc, ← LocallyFreePolynomialModels.PolynomialTheory.modelPullback_comp, same]

/-- Fixing the entire reduct is exactly the original shared-sort carrier equations. -/
theorem namedReduct_fixes_iff {S : PolynomialTheory.{u}} (names : SignatureNames K S.obj.signature)
    {data : SharedModels X K} {A B : LocallyFreePolynomialModels X S.obj}
    (a : (namedReduct (T := S) names).obj A = data)
    (b : (namedReduct (T := S) names).obj B = data)
    (H : A ⟶ B) :
    (namedReduct (T := S) names).map H ≫ eqToHom b = eqToHom a ↔
      ∀ s : K.SortType, H.onSort (names.onSort s) =
        eqToHom (congrArg (fun M : SharedModels X K => M.str.carrier s) (a.trans b.symm)) := by
  have identity : (namedReduct (T := S) names).map H = eqToHom (a.trans b.symm) ↔
      (namedReduct (T := S) names).map H ≫ eqToHom b = eqToHom a := by
    constructor
    · intro h
      rw [h, eqToHom_trans]
    · intro h
      calc
        _ = (namedReduct (T := S) names).map H ≫ eqToHom b ≫ eqToHom b.symm := by
          simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
        _ = _ := by rw [← Category.assoc, h, eqToHom_trans]
  rw [← identity]
  constructor
  · intro h s
    have component := congrArg
      (fun k : (namedReduct (T := S) names).obj A ⟶ (namedReduct (T := S) names).obj B => k.hom.onSort s) h
    simpa only [namedReduct_map_onSort, SharedModels.eqToHom_onSort] using component
  · intro h
    apply InducedCategory.hom_ext
    apply LocallyFreePolynomialModels.Hom.ext
    funext s
    simpa only [namedReduct_map_onSort, SharedModels.eqToHom_onSort] using h s

end SHIGURE.PolynomialRealizations.FixedShared
