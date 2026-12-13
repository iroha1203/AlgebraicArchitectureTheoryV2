import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedCoefficient
import Formal.SHIGURE.Part3.SemanticChanges.TotalModificationTransport

/-! # Native unit and tower comparisons over the original shared polynomial datum

The actual total coefficient comparisons use the original module comparisons.
Their images under the full named reduct are the comparisons on the whole
shared datum, with both fixed-fiber endpoint identifications included.
-/

universe u j h

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open LocallyFreePolynomialModels SheafContextFamilies NativeFixedReduct NativeSetFixedTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]
variable {X Y Z : Scheme.{u}}
variable {J : Type j} [Category.{h} J] (D : SetTheory.ChosenInterpretations.{u} J)
  [∀ i, IsEmpty (D.presentation i).signature.Rel]
  [∀ i, IsEmpty (D.presentation i).signature.Partial]

/-- The shared signature has no relations, so its theory admits the polynomial coefficient unit of
Proposition 7.9(4). -/
local instance coherenceEmptyTheoryRelIsEmpty : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- The absence of shared partial operations permits the total polynomial model comparison for
coefficient towers in Proposition 7.9(4). -/
local instance coherenceEmptyTheoryPartialIsEmpty : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

/-- The original chosen unit on the whole total category. -/
def totalCoefficientUnit (U : D.ClosedContextFamily) (X : Scheme.{u}) :
    totalCoefficientChange D U (𝟙 X) ≅ 𝟭 _ :=
  TotalModificationTransport.mapModificationIso ((chosenCoefficientFamily D U).mapId ⟨op X⟩) ≪≫
    Pseudofunctor.CoGrothendieck.mapIdIso (chosenModels D U X).toPseudoFunctor'

/-- The original chosen compositor on the whole total category. -/
def totalCoefficientTower (U : D.ClosedContextFamily) (f : Y ⟶ X) (g : Z ⟶ Y) :
    totalCoefficientChange D U f ⋙ totalCoefficientChange D U g ≅ totalCoefficientChange D U (g ≫ f) :=
  (Pseudofunctor.CoGrothendieck.mapCompIso
    ((chosenCoefficientFamily D U).map f.op.toLoc) ((chosenCoefficientFamily D U).map g.op.toLoc)).symm ≪≫
    TotalModificationTransport.mapModificationIso
      (((chosenCoefficientFamily D U).mapComp f.op.toLoc g.op.toLoc).symm)

/-- The actual whole unit uses the exact fiber unit of the chosen coefficient family. -/
theorem totalCoefficientUnit_component (U : D.ClosedContextFamily)
    (A : TotalCategory (chosenModels D U X).toPseudoFunctor') :
    (totalCoefficientUnit D U X).hom.app A =
      verticalArrow (chosenModels D U X) A.base
        (((chosenCoefficientFamily D U).coefficientUnit (op X) A.base).hom.app A.fiber) := by
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The actual whole compositor uses the exact fiber compositor of the chosen coefficient family. -/
theorem totalCoefficientTower_component (U : D.ClosedContextFamily) (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : TotalCategory (chosenModels D U X).toPseudoFunctor') :
    (totalCoefficientTower D U f g).hom.app A =
      verticalArrow (chosenModels D U Z) A.base
        (((chosenCoefficientFamily D U).coefficientComposition f.op g.op A.base).hom.app A.fiber) := by
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- With unchanged carrier endpoints, equality transports act by the native carrier identity. -/
private theorem sharedCastOnSort {A B : SharedModels X K} (a : A = B) (s : K.SortType) :
    HEq ((eqToHom a).hom.onSort s) (𝟙 (A.str.carrier s)) := by
  cases a
  rfl

/-- Read composition at an original shared carrier before substituting total objects. -/
private theorem sharedCompOnSort {A B C : SharedModels X K} (H : A ⟶ B) (L : B ⟶ C)
    (s : K.SortType) : (H ≫ L).hom.onSort s = H.hom.onSort s ≫ L.hom.onSort s :=
  rfl

/-- A vertical total arrow is read by the original named reduct at its theory. -/
private theorem totalReduct_vertical (U : NamedContext D K) (i : J)
    {A B : (chosenModels D U.ctx X).obj (op i)} (H : A ⟶ B) :
    (totalReduct D U X).map (verticalArrow (chosenModels D U.ctx X) i H) =
      (namedReduct (T := (ContextFamilies.chosenTheory D U.ctx).obj i) (U.names i).val).map H :=
  ordinaryTotalReduct_vertical (chosenModels D U.ctx X) (SharedModels X K)
    (reductTransformation D U X) i H

/-- The chosen unit reads the original module pullback unit on every native sort. -/
private theorem chosenUnit_onSort (U : D.ClosedContextFamily)
    (A : TotalCategory (chosenModels D U X).toPseudoFunctor')
    (s : ((ContextFamilies.chosenTheory D U).obj A.base).obj.signature.SortType) :
    (((chosenCoefficientFamily D U).coefficientUnit (op X) A.base).hom.app A.fiber).onSort s =
      (Scheme.Modules.pullbackId X).hom.app (A.fiber.str.carrier s) :=
  rfl

/-- The chosen tower reads the original module pullback compositor on every native sort. -/
private theorem chosenTower_onSort (U : D.ClosedContextFamily) (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : TotalCategory (chosenModels D U X).toPseudoFunctor')
    (s : ((ContextFamilies.chosenTheory D U).obj A.base).obj.signature.SortType) :
    (((chosenCoefficientFamily D U).coefficientComposition f.op g.op A.base).hom.app A.fiber).onSort s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.fiber.str.carrier s) :=
  rfl

/-- The original total unit comparison lifts the native unit of the shared datum. -/
theorem coefficientTotal_unit_square (U : NamedContext D K) (data : SharedModels X K)
    (A : FixedTotal D U data) :
    (totalReduct D U X).map ((totalCoefficientUnit D U.ctx X).hom.app A.val) ≫ eqToHom A.property =
      eqToHom (((coefficientTotal D U (𝟙 X) data).obj A).property) ≫
        (SharedModels.pullbackId X).hom.app data := by
  rw [totalCoefficientUnit_component, totalReduct_vertical]
  rcases A with ⟨A, rfl⟩
  let data₀ := (totalReduct D U X).obj A
  let A₀ : FixedTotal D U data₀ := ⟨A, rfl⟩
  let changed := (coefficientTotal D U (𝟙 X) data₀).obj A₀
  simp only [eqToHom_refl, Category.comp_id]
  apply SharedModels.hom_ext
  intro s
  have cast := eq_of_heq (sharedCastOnSort changed.property s)
  simp only [sharedCompOnSort, namedReduct_map_onSort, chosenUnit_onSort,
    SharedModels.pullbackId_hom_onSort, cast]
  let unit := (Scheme.Modules.pullbackId X).hom.app (A.fiber.str.carrier ((U.names A.base).val.onSort s))
  exact (Category.id_comp unit).symm

/-- The original total compositor lifts the native tower of the entire shared datum. -/
theorem coefficientTotal_tower_square (U : NamedContext D K) (f : Y ⟶ X) (g : Z ⟶ Y)
    (data : SharedModels X K) (A : FixedTotal D U data) :
    let Af := (coefficientTotal D U f data).obj A
    let Afg := (coefficientTotal D U g ((SharedModels.pullback f).obj data)).obj Af
    let Adirect := (coefficientTotal D U (g ≫ f) data).obj A
    (totalReduct D U Z).map ((totalCoefficientTower D U.ctx f g).hom.app A.val) ≫
      eqToHom Adirect.property = eqToHom Afg.property ≫ (SharedModels.pullbackComp f g).hom.app data := by
  dsimp only
  rw [totalCoefficientTower_component, totalReduct_vertical]
  rcases A with ⟨A, rfl⟩
  let data₀ := (totalReduct D U X).obj A
  let A₀ : FixedTotal D U data₀ := ⟨A, rfl⟩
  let Af := (coefficientTotal D U f data₀).obj A₀
  let Afg := (coefficientTotal D U g ((SharedModels.pullback f).obj data₀)).obj Af
  let Adirect := (coefficientTotal D U (g ≫ f) data₀).obj A₀
  apply SharedModels.hom_ext
  intro s
  have castIterated := eq_of_heq (sharedCastOnSort Afg.property s)
  have castDirect := eq_of_heq (sharedCastOnSort Adirect.property s)
  simp only [sharedCompOnSort, namedReduct_map_onSort, chosenTower_onSort,
    SharedModels.pullbackComp_hom_onSort, castDirect, castIterated]
  let tower := (Scheme.Modules.pullbackComp g f).hom.app (A.fiber.str.carrier ((U.names A.base).val.onSort s))
  exact (Category.comp_id tower).trans (Category.id_comp tower).symm

/-- The native coefficient unit on all whole changes and endpoint comparisons. -/
def totalCoefficientChangesUnit (U : D.ClosedContextFamily) (X : Scheme.{u}) :
    mapChanges (totalCoefficientChange D U (𝟙 X)) ≅ 𝟭 _ :=
  mapChangesIso (totalCoefficientUnit D U X) ≪≫ mapChangesId _

/-- The native coefficient tower on all whole changes and endpoint comparisons. -/
def totalCoefficientChangesTower (U : D.ClosedContextFamily) (f : Y ⟶ X) (g : Z ⟶ Y) :
    mapChanges (totalCoefficientChange D U f) ⋙ mapChanges (totalCoefficientChange D U g) ≅
      mapChanges (totalCoefficientChange D U (g ≫ f)) :=
  (mapChangesComp _ _).symm ≪≫ mapChangesIso (totalCoefficientTower D U f g)

end SHIGURE.PolynomialRealizations.FixedShared
