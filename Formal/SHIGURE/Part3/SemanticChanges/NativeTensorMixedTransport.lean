import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTotalComparisons
import Formal.SHIGURE.Part3.SemanticChanges.TotalModificationTransport

/-! # Actual native mixed changes under coefficient and supported-context transport

The actual scalar-extension and context functors act on the existing total
category. Explicit raw-object recovery transports every independent primitive
map and every comparison, with the original η, κ and χ components retained.
-/

universe u j h x
noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- The actual completed native coefficient family reindexed by the original theory functor. -/
def mixedCoefficientFamily (E : J ⥤ Presentation k) :
    CoefficientTheoryFamily (CommAlgCat.{u} k) J :=
  (tensorRows k).reindexFamily E.op tensorUnitNatural tensorCompNatural

/-- The coefficient action is the original native scalar extension on every model and map. -/
theorem mixedCoefficientFamily_change (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (i : J) :
    (mixedCoefficientFamily E).coefficientChange b i = coefficientChange (E.obj i) b := rfl

/-- Native scalar extension acts on the completed actual total category. -/
def mixedTotalCoefficientChange (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E S) :=
  Pseudofunctor.CoGrothendieck.map ((mixedCoefficientFamily E).map b.toLoc)

/-- Actual total coefficient transport retains every original theory index. -/
@[simp] theorem mixedTotalCoefficientChange_base (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (X : TotalCategory (mixedSemantics E R)) :
    ((mixedTotalCoefficientChange E b).obj X).base = X.base := rfl

/-- Every whole native endpoint is the original scalar extension, with its Laws unchanged. -/
@[simp] theorem mixedTotalCoefficientChange_obj (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (X : TotalCategory (mixedSemantics E R)) :
    ((mixedTotalCoefficientChange E b).obj X).fiber =
      (coefficientChange (E.obj X.base) b).obj X.fiber := rfl

/-- The original translation index is retained on every actual state arrow. -/
@[simp] theorem mixedTotalCoefficientChange_map_base (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) {X Y : TotalCategory (mixedSemantics E R)}
    (f : X ⟶ Y) : ((mixedTotalCoefficientChange E b).map f).base = f.base := rfl

/-- The whole state map is native scalar extension followed by the actual interchange χ. -/
theorem mixedTotalCoefficientChange_state (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) {X Y : TotalCategory (mixedSemantics E R)}
    (f : X ⟶ Y) :
    HEq ((mixedTotalCoefficientChange E b).map f).fiber
      (@CategoryStruct.comp ((mixedCoefficientFamily E).fiber S X.base)
        ((mixedCoefficientFamily E).fiber S X.base).str.toCategoryStruct _ _ _
        (((mixedCoefficientFamily E).coefficientChange b X.base).map f.fiber)
        (((mixedCoefficientFamily E).interchange b f.base).hom.app Y.fiber)) := HEq.rfl

/-- The coefficient unit is the original native modification on the actual total category. -/
def mixedTotalCoefficientUnit (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :
    mixedTotalCoefficientChange E (𝟙 R) ≅ 𝟭 (TotalCategory (mixedSemantics E R)) :=
  TotalModificationTransport.mapModificationIso ((mixedCoefficientFamily E).mapId ⟨R⟩) ≪≫
    Pseudofunctor.CoGrothendieck.mapIdIso (mixedSemantics E R)

/-- Two successive changes retain the actual native coefficient compositor. -/
def mixedTotalCoefficientComposition (E : J ⥤ Presentation k)
    {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) :
    mixedTotalCoefficientChange E b ⋙ mixedTotalCoefficientChange E c ≅
      mixedTotalCoefficientChange E (b ≫ c) :=
  (Pseudofunctor.CoGrothendieck.mapCompIso
    ((mixedCoefficientFamily E).map b.toLoc) ((mixedCoefficientFamily E).map c.toLoc)).symm ≪≫
      TotalModificationTransport.mapModificationIso
        (((mixedCoefficientFamily E).mapComp b.toLoc c.toLoc).symm)

/-- Any actual total functor transports every original raw mixed object and comparison. -/
def mixedTransport {E E' : J ⥤ Presentation k} {R S : CommAlgCat.{u} k}
    (L : TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E' S)) :
    TotalMixedGroupoid E R ⥤ TotalMixedGroupoid E' S :=
  (totalMixedEquivalence E R).functor ⋙ mapChanges L ⋙ (totalMixedEquivalence E' S).inverse

/-- The whole actual mapped arrow is read into the original raw data by the explicit inverse. -/
@[simp] theorem mixedTransport_obj {E E' : J ⥤ Presentation k} {R S : CommAlgCat.{u} k}
    (L : TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E' S))
    (X : TotalMixedGroupoid E R) :
    (mixedTransport L).obj X = TotalMixedObject.ofArrow (L.mapArrow.obj X.toArrow) := rfl

/-- Whole raw-arrow recovery is proved once with abstract actual endpoint functors. -/
theorem mixedTransport_arrow {E E' : J ⥤ Presentation k} {R S : CommAlgCat.{u} k}
    (L : TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E' S))
    (X : TotalMixedGroupoid E R) :
    TotalMixedObject.toArrow (E := E') (R := S)
        ((mixedTransport (E := E) (E' := E') (R := R) (S := S) L).obj X) =
      L.mapArrow.obj (TotalMixedObject.toArrow (E := E) (R := R) X) :=
  TotalMixedObject.toArrow_ofArrow (E := E') (R := S)
    (L.mapArrow.obj (TotalMixedObject.toArrow (E := E) (R := R) X))

/-- Evaluation and transport agree on all original objects and all comparisons. -/
def mixedTransport_naturality {E E' : J ⥤ Presentation k} {R S : CommAlgCat.{u} k}
    (L : TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E' S)) :
    mixedTransport L ⋙ (totalMixedEquivalence E' S).functor ≅
      (totalMixedEquivalence E R).functor ⋙ mapChanges L :=
  Functor.isoWhiskerLeft ((totalMixedEquivalence E R).functor ⋙ mapChanges L)
    (totalMixedEquivalence E' S).counitIso ≪≫
      (Functor.rightUnitor ((totalMixedEquivalence E R).functor ⋙ mapChanges L))

/-- Actual native coefficient change transports all independent primitive changes and comparisons. -/
def mixedCoefficientTransport (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) : TotalMixedGroupoid E R ⥤ TotalMixedGroupoid E S :=
  mixedTransport (E := E) (E' := E) (R := R) (S := S) (mixedTotalCoefficientChange E b)

/-- The complete changed raw object evaluates to the actual image of the original whole total arrow. -/
theorem mixedCoefficientTransport_arrow (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (X : TotalMixedGroupoid E R) :
    ((mixedCoefficientTransport E b).obj X).toArrow =
      (mixedTotalCoefficientChange E b).mapArrow.obj X.toArrow :=
  TotalMixedObject.toArrow_ofArrow (E := E) (R := S)
    ((mixedTotalCoefficientChange E b).mapArrow.obj X.toArrow)

/-- Every original comparison is recovered after coefficient transport with its whole actual counit. -/
theorem mixedCoefficientTransport_comparison (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) {X Y : TotalMixedGroupoid E R} (f : X ⟶ Y) :
    (totalMixedEquivalence E S).functor.map ((mixedCoefficientTransport E b).map f) ≫
        ((mixedTransport_naturality (E := E) (E' := E) (R := R) (S := S) (mixedTotalCoefficientChange E b)).app Y).hom =
      ((mixedTransport_naturality (E := E) (E' := E) (R := R) (S := S) (mixedTotalCoefficientChange E b)).app X).hom ≫
        (mapChanges (mixedTotalCoefficientChange E b)).map
          ((totalMixedEquivalence E R).functor.map f) :=
  (mixedTransport_naturality (E := E) (E' := E) (R := R) (S := S) (mixedTotalCoefficientChange E b)).hom.naturality f

variable {D : ChosenInterpretations k J} (A : ChosenIdentifications D)

/-- The original supported context restriction acts on every original native mixed change and comparison. -/
def mixedContextTransport {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) :
    TotalMixedGroupoid (restrictedTheoryFunctor A V) R ⥤
      TotalMixedGroupoid (restrictedTheoryFunctor A U) R :=
  mixedTransport (E := restrictedTheoryFunctor A V) (E' := restrictedTheoryFunctor A U)
    (R := R) (S := R) (chosenModelRestriction A (U := U) (V := V) inside R)

/-- Context transport reads the same actual whole arrow at the original retained theory index. -/
theorem mixedContextTransport_arrow {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (X : TotalMixedGroupoid (restrictedTheoryFunctor A V) R) :
    TotalMixedObject.toArrow (E := restrictedTheoryFunctor A U) (R := R)
        ((mixedContextTransport A (U := U) (V := V) inside R).obj X) =
      (chosenModelRestriction A (U := U) (V := V) inside R).mapArrow.obj
        (TotalMixedObject.toArrow (E := restrictedTheoryFunctor A V) (R := R) X) := by
  have wholeFunctor :
      mixedContextTransport A (U := U) (V := V) inside R =
        mixedTransport (E := restrictedTheoryFunctor A V) (E' := restrictedTheoryFunctor A U)
          (R := R) (S := R) (chosenModelRestriction A (U := U) (V := V) inside R) := rfl
  exact (congrArg
    (fun L : TotalMixedGroupoid (restrictedTheoryFunctor A V) R ⥤
        TotalMixedGroupoid (restrictedTheoryFunctor A U) R =>
      TotalMixedObject.toArrow (E := restrictedTheoryFunctor A U) (R := R) (L.obj X))
    wholeFunctor).trans
      (mixedTransport_arrow (E := restrictedTheoryFunctor A V) (E' := restrictedTheoryFunctor A U)
        (R := R) (S := R) (chosenModelRestriction A (U := U) (V := V) inside R) X)

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified

open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- The actual completed native coefficient family reindexed by the original theory functor. -/
def mixedCoefficientFamily (E : J ⥤ Presentation k) :
    CoefficientTheoryFamily (CommAlgCat.{u} k) J :=
  (tensorRows k).reindexFamily E.op tensorUnitNatural tensorCompNatural

/-- The coefficient action is the original native scalar extension on every model and map. -/
theorem mixedCoefficientFamily_change (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (i : J) :
    (mixedCoefficientFamily E).coefficientChange b i = coefficientChange (E.obj i) b := rfl

/-- Native scalar extension acts on the completed actual total category. -/
def mixedTotalCoefficientChange (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E S) :=
  Pseudofunctor.CoGrothendieck.map ((mixedCoefficientFamily E).map b.toLoc)

/-- Actual total coefficient transport retains every original theory index. -/
@[simp] theorem mixedTotalCoefficientChange_base (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (X : TotalCategory (mixedSemantics E R)) :
    ((mixedTotalCoefficientChange E b).obj X).base = X.base := rfl

/-- Every whole native endpoint is the original scalar extension, with its Laws unchanged. -/
@[simp] theorem mixedTotalCoefficientChange_obj (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (X : TotalCategory (mixedSemantics E R)) :
    ((mixedTotalCoefficientChange E b).obj X).fiber =
      (coefficientChange (E.obj X.base) b).obj X.fiber := rfl

/-- The original translation index is retained on every actual state arrow. -/
@[simp] theorem mixedTotalCoefficientChange_map_base (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) {X Y : TotalCategory (mixedSemantics E R)}
    (f : X ⟶ Y) : ((mixedTotalCoefficientChange E b).map f).base = f.base := rfl

/-- The whole state map is native scalar extension followed by the actual interchange χ. -/
theorem mixedTotalCoefficientChange_state (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) {X Y : TotalCategory (mixedSemantics E R)}
    (f : X ⟶ Y) :
    HEq ((mixedTotalCoefficientChange E b).map f).fiber
      (@CategoryStruct.comp ((mixedCoefficientFamily E).fiber S X.base)
        ((mixedCoefficientFamily E).fiber S X.base).str.toCategoryStruct _ _ _
        (((mixedCoefficientFamily E).coefficientChange b X.base).map f.fiber)
        (((mixedCoefficientFamily E).interchange b f.base).hom.app Y.fiber)) := HEq.rfl

/-- The coefficient unit is the original native modification on the actual total category. -/
def mixedTotalCoefficientUnit (E : J ⥤ Presentation k) (R : CommAlgCat.{u} k) :
    mixedTotalCoefficientChange E (𝟙 R) ≅ 𝟭 (TotalCategory (mixedSemantics E R)) :=
  TotalModificationTransport.mapModificationIso ((mixedCoefficientFamily E).mapId ⟨R⟩) ≪≫
    Pseudofunctor.CoGrothendieck.mapIdIso (mixedSemantics E R)

/-- Two successive changes retain the actual native coefficient compositor. -/
def mixedTotalCoefficientComposition (E : J ⥤ Presentation k)
    {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) :
    mixedTotalCoefficientChange E b ⋙ mixedTotalCoefficientChange E c ≅
      mixedTotalCoefficientChange E (b ≫ c) :=
  (Pseudofunctor.CoGrothendieck.mapCompIso
    ((mixedCoefficientFamily E).map b.toLoc) ((mixedCoefficientFamily E).map c.toLoc)).symm ≪≫
      TotalModificationTransport.mapModificationIso
        (((mixedCoefficientFamily E).mapComp b.toLoc c.toLoc).symm)

/-- Any actual total functor transports every original raw mixed object and comparison. -/
def mixedTransport {E E' : J ⥤ Presentation k} {R S : CommAlgCat.{u} k}
    (L : TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E' S)) :
    TotalMixedGroupoid E R ⥤ TotalMixedGroupoid E' S :=
  (totalMixedEquivalence E R).functor ⋙ mapChanges L ⋙ (totalMixedEquivalence E' S).inverse

/-- The whole actual mapped arrow is read into the original raw data by the explicit inverse. -/
@[simp] theorem mixedTransport_obj {E E' : J ⥤ Presentation k} {R S : CommAlgCat.{u} k}
    (L : TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E' S))
    (X : TotalMixedGroupoid E R) :
    (mixedTransport L).obj X = TotalMixedObject.ofArrow (L.mapArrow.obj X.toArrow) := rfl

/-- Whole raw-arrow recovery is proved once with abstract actual endpoint functors. -/
theorem mixedTransport_arrow {E E' : J ⥤ Presentation k} {R S : CommAlgCat.{u} k}
    (L : TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E' S))
    (X : TotalMixedGroupoid E R) :
    TotalMixedObject.toArrow (E := E') (R := S)
        ((mixedTransport (E := E) (E' := E') (R := R) (S := S) L).obj X) =
      L.mapArrow.obj (TotalMixedObject.toArrow (E := E) (R := R) X) :=
  TotalMixedObject.toArrow_ofArrow (E := E') (R := S)
    (L.mapArrow.obj (TotalMixedObject.toArrow (E := E) (R := R) X))

/-- Evaluation and transport agree on all original objects and all comparisons. -/
def mixedTransport_naturality {E E' : J ⥤ Presentation k} {R S : CommAlgCat.{u} k}
    (L : TotalCategory (mixedSemantics E R) ⥤ TotalCategory (mixedSemantics E' S)) :
    mixedTransport L ⋙ (totalMixedEquivalence E' S).functor ≅
      (totalMixedEquivalence E R).functor ⋙ mapChanges L :=
  Functor.isoWhiskerLeft ((totalMixedEquivalence E R).functor ⋙ mapChanges L)
    (totalMixedEquivalence E' S).counitIso ≪≫
      (Functor.rightUnitor ((totalMixedEquivalence E R).functor ⋙ mapChanges L))

/-- Actual native coefficient change transports all independent primitive changes and comparisons. -/
def mixedCoefficientTransport (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) : TotalMixedGroupoid E R ⥤ TotalMixedGroupoid E S :=
  mixedTransport (E := E) (E' := E) (R := R) (S := S) (mixedTotalCoefficientChange E b)

/-- The complete changed raw object evaluates to the actual image of the original whole total arrow. -/
theorem mixedCoefficientTransport_arrow (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (X : TotalMixedGroupoid E R) :
    ((mixedCoefficientTransport E b).obj X).toArrow =
      (mixedTotalCoefficientChange E b).mapArrow.obj X.toArrow :=
  TotalMixedObject.toArrow_ofArrow (E := E) (R := S)
    ((mixedTotalCoefficientChange E b).mapArrow.obj X.toArrow)

/-- Every original comparison is recovered after coefficient transport with its whole actual counit. -/
theorem mixedCoefficientTransport_comparison (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) {X Y : TotalMixedGroupoid E R} (f : X ⟶ Y) :
    (totalMixedEquivalence E S).functor.map ((mixedCoefficientTransport E b).map f) ≫
        ((mixedTransport_naturality (E := E) (E' := E) (R := R) (S := S) (mixedTotalCoefficientChange E b)).app Y).hom =
      ((mixedTransport_naturality (E := E) (E' := E) (R := R) (S := S) (mixedTotalCoefficientChange E b)).app X).hom ≫
        (mapChanges (mixedTotalCoefficientChange E b)).map
          ((totalMixedEquivalence E R).functor.map f) :=
  (mixedTransport_naturality (E := E) (E' := E) (R := R) (S := S) (mixedTotalCoefficientChange E b)).hom.naturality f

variable {D : ChosenContextInterpretations.{u,j,h,x} k J}

/-- The supported native specified-domain restriction transports all original mixed data and comparisons. -/
def mixedContextTransport (D : ChosenContextInterpretations.{u,j,h,x} k J)
    {U V : D.ContextFamily} (inside : U ≤ V) (R : CommAlgCat.{u} k) :
    TotalMixedGroupoid (restrictedTheoryFunctor D V) R ⥤
      TotalMixedGroupoid (restrictedTheoryFunctor D U) R :=
  mixedTransport (E := restrictedTheoryFunctor D V) (E' := restrictedTheoryFunctor D U)
    (R := R) (S := R) (chosenModelRestriction D (U := U) (V := V) inside R)

/-- The whole specified-domain arrow is restricted with its original index and complete native state. -/
theorem mixedContextTransport_arrow {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (X : TotalMixedGroupoid (restrictedTheoryFunctor D V) R) :
    TotalMixedObject.toArrow (E := restrictedTheoryFunctor D U) (R := R)
        ((mixedContextTransport D (U := U) (V := V) inside R).obj X) =
      (chosenModelRestriction D (U := U) (V := V) inside R).mapArrow.obj
        (TotalMixedObject.toArrow (E := restrictedTheoryFunctor D V) (R := R) X) := by
  have wholeFunctor :
      mixedContextTransport D (U := U) (V := V) inside R =
        mixedTransport (E := restrictedTheoryFunctor D V) (E' := restrictedTheoryFunctor D U)
          (R := R) (S := R) (chosenModelRestriction D (U := U) (V := V) inside R) := rfl
  exact (congrArg
    (fun L : TotalMixedGroupoid (restrictedTheoryFunctor D V) R ⥤
        TotalMixedGroupoid (restrictedTheoryFunctor D U) R =>
      TotalMixedObject.toArrow (E := restrictedTheoryFunctor D U) (R := R) (L.obj X))
    wholeFunctor).trans
      (mixedTransport_arrow (E := restrictedTheoryFunctor D V) (E' := restrictedTheoryFunctor D U)
        (R := R) (S := R) (chosenModelRestriction D (U := U) (V := V) inside R) X)

end SHIGURE.SemanticChanges.TensorTheory.Specified

namespace SHIGURE.SemanticChanges.TensorTheory
open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- The original coefficient action on a generic original total state reads its
native square before any supported-context functor or fixed model is chosen.
The erasure is the original cartesian state computation, and the square is the
original native functor equality; no completed comparison is supplied. -/
theorem mixed_cartesian_native_state (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    {X Y : TotalCategory (mixedSemantics E R)} (H : X ⟶ Y)
    (e : X.fiber = ((mixedModels E R).map H.base.op).toFunctor.obj Y.fiber)
    (erased : H.fiber = eqToHom e)
    (q : ((mixedModels E R).map H.base.op).toFunctor ⋙ coefficientChange (E.obj X.base) b =
      coefficientChange (E.obj Y.base) b ⋙ ((mixedModels E S).map H.base.op).toFunctor) :
    HEq ((mixedTotalCoefficientChange E b).map H).fiber
      ((eqToIso q).hom.app Y.fiber) :=
  TheoryRows.reindexed_cartesian_native_state
    (tensorRows k) tensorUnitNatural tensorCompNatural E b
    (X := X) (Y := Y) H e erased q

end SHIGURE.SemanticChanges.TensorTheory

namespace SHIGURE.SemanticChanges.TensorTheory.Specified
open CategoryTheory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- The original coefficient action on a generic original total state reads its
native square before any supported-context functor or fixed model is chosen.
The erasure is the original cartesian state computation, and the square is the
original native functor equality; no completed comparison is supplied. -/
theorem mixed_cartesian_native_state (E : J ⥤ Presentation k)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S)
    {X Y : TotalCategory (mixedSemantics E R)} (H : X ⟶ Y)
    (e : X.fiber = ((mixedModels E R).map H.base.op).toFunctor.obj Y.fiber)
    (erased : H.fiber = eqToHom e)
    (q : ((mixedModels E R).map H.base.op).toFunctor ⋙ coefficientChange (E.obj X.base) b =
      coefficientChange (E.obj Y.base) b ⋙ ((mixedModels E S).map H.base.op).toFunctor) :
    HEq ((mixedTotalCoefficientChange E b).map H).fiber
      ((eqToIso q).hom.app Y.fiber) :=
  TheoryRows.reindexed_cartesian_native_state
    (tensorRows k) tensorUnitNatural tensorCompNatural E b
    (X := X) (Y := Y) H e erased q

end SHIGURE.SemanticChanges.TensorTheory.Specified
