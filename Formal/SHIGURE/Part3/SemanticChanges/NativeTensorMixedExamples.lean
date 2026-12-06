import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTotalComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorGateExamples
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorStateReadouts

/-! # Original tensor primitives, sort exchange and three actual compositors

The same nonempty integral language has a fixed scalar sort and two exchanged
variable sorts. Independent raw linear maps enter the original total category.
Their actual two-step and three-step state maps read the translated middle
sort and retain the native κ components. Distinct nullary values also test
the translated preservation condition itself.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.MixedExamples

open CategoryTheory TensorRealization NativeGateExamples

/-- The original integral scalar algebra. -/
noncomputable def scalars := CommAlgCat.of ℤ ℤ

/-- Keep the original three carrier sorts and choose an independent nullary primitive value. -/
noncomputable def pointedModel (r : ℤ) : Models NativeGateExamples.theory scalars := by
  change Models NativeGateExamples.theory ℤ
  refine ⟨?_, ?_⟩
  · exact {
      carrier := fun _ => ModuleCat.of ℤ ℤ
      total _ := {
        toFun := fun _ => r
        map_update_add' _ i _ _ := nomatch i.2
        map_update_smul' _ i _ _ := nomatch i.2 }
      quantity q := nomatch q }
  · intro l
    exact nomatch l

/-- The independent raw identity family at the original translated target sorts. -/
noncomputable def identityCarriers :
    CarrierMaps (Interpretation.identity NativeGateExamples.theory) (pointedModel 0) (pointedModel 1) :=
  fun _ => LinearMap.id

/-- The total primitive equation itself rejects the raw maps between lawful zero and one endpoints. -/
theorem translated_constant_rejected :
    ¬ TranslatedPreserves (Interpretation.identity NativeGateExamples.theory)
      (pointedModel 0) (pointedModel 1) identityCarriers := by
  intro preserves
  let H : PrimitiveModelMap (Interpretation.identity NativeGateExamples.theory)
      (pointedModel 0) (pointedModel 1) := ⟨identityCarriers, preserves⟩
  let f : pointedModel 0 ⟶ pointedModel 1 := H.toModelHom ≫ eqToHom
    (Functor.congr_obj (modelPullback_identity NativeGateExamples.theory scalars) (pointedModel 1))
  have value := f.hom.preservesTotal () (fun i => nomatch i.2)
  change f.hom.onSort none (0 : ℤ) = (1 : ℤ) at value
  rw [map_zero] at value
  exact Int.zero_ne_one value

/-- The same actual primitive interpretation admits every original lawful endpoint identity. -/
noncomputable def pointedIdentity (r : ℤ) :
    PrimitiveModelMap (Interpretation.identity NativeGateExamples.theory) (pointedModel r) (pointedModel r) :=
  PrimitiveModelMap.ofModelHom (eqToHom
    (Functor.congr_obj (modelPullback_identity NativeGateExamples.theory scalars) (pointedModel r)).symm)

/-- The positive case is passed through the full native Hom equivalence with whole raw recovery. -/
theorem pointedIdentity_recovered (r : ℤ) :
    PrimitiveModelMap.ofModelHom (pointedIdentity r).toModelHom = pointedIdentity r :=
  PrimitiveModelMap.ofModelHom_toModelHom _

/-- Exchange both variable sorts while keeping the original shared scalar sort. -/
def swapSort : NativeGateExamples.SortName → NativeGateExamples.SortName
  | none => none
  | some b => some (!b)

/-- A genuine native tensor interpretation exchanges sorts and preserves the written constant. -/
noncomputable def swap : Interpretation NativeGateExamples.theory NativeGateExamples.theory where
  onSort := swapSort
  total _ := .total ()
  quantity q := nomatch q
  lawProof l := nomatch l

/-- Sort exchange is nonidentity on the original variable-sort vocabulary. -/
theorem swapSort_nonidentity : swapSort (some false) ≠ some false := by decide

/-- Independent raw scalar maps satisfy the actual translated tensor equations after sort exchange. -/
noncomputable def rawSwap (R : CommAlgCat.{0} ℤ) (a b : R) :
    PrimitiveModelMap swap (NativeGateExamples.model R) (NativeGateExamples.model R) := by
  refine ⟨NativeGateExamples.carrierMaps R a b, ⟨?_, ?_⟩⟩
  · intro f xs
    change (0 : R) = operation (NativeGateExamples.model R).obj swapSort
      (NativeGateExamples.signature.totalArity f)
      ((swap.total f).mapScalars (algebraMap ℤ R)) _
    simp [operation, swap, NativeGateExamples.model, TensorExpression.eval,
      TensorExpression.mapScalars]
    rfl
  · intro q
    exact nomatch q

/-- The existing global native total semantics is used without a replacement category. -/
abbrev NativeTotal (R : CommAlgCat.{0} ℤ) :=
  TotalCategory (mixedSemantics (𝟭 (Presentation ℤ)) R)

/-- The whole original integral model at its actual theory index. -/
noncomputable def totalModel (R : CommAlgCat.{0} ℤ) : NativeTotal R :=
  ⟨NativeGateExamples.theory, NativeGateExamples.model R⟩

/-- The original sort-changing raw maps generate an actual total edge. -/
noncomputable def change (R : CommAlgCat.{0} ℤ) (a b : R) : totalModel R ⟶ totalModel R :=
  ⟨swap.arrow, (rawSwap R a b).toModelHom⟩

/-- The same independent data enter the all-theory mixed object groupoid. -/
noncomputable def mixedObject (R : CommAlgCat.{0} ℤ) (a b : R) :
    TotalMixedGroupoid (𝟭 (Presentation ℤ)) R :=
  ⟨NativeGateExamples.theory, NativeGateExamples.theory, swap.arrow,
    NativeGateExamples.model R, NativeGateExamples.model R,
    ⟨(rawSwap R a b).val, (rawSwap R a b).property⟩⟩

/-- The actual change and the independently constructed raw mixed object are the same whole arrow. -/
theorem mixedObject_arrow (R : CommAlgCat.{0} ℤ) (a b : R) :
    (mixedObject R a b).toArrow = Arrow.mk (change R a b) := rfl

/-- Equality transport retains the actual original model carrier value. -/
private theorem model_eqToHom_apply (R : CommAlgCat.{0} ℤ)
    {A B : Models NativeGateExamples.theory R} (e : A = B)
    (s : NativeGateExamples.SortName) (x : A.obj.carrier s) :
    (eqToHom e).hom.onSort s x =
      cast (congrArg (fun M : Models NativeGateExamples.theory R => (M.obj.carrier s : Type)) e) x := by
  cases e
  rfl

/-- The actual native κ compares the two original evaluated pullbacks. -/
noncomputable def nativeKappa
    (i j : Interpretation NativeGateExamples.theory NativeGateExamples.theory)
    (R : CommAlgCat.{0} ℤ) :
    (modelPullback i R).obj ((modelPullback j R).obj (NativeGateExamples.model R)) ⟶
      (modelPullback (j.comp i) R).obj (NativeGateExamples.model R) :=
  eqToHom (Functor.congr_obj (modelPullback_comp i j R) (NativeGateExamples.model R))

/-- The real κ component acts identically on every original constant carrier module. -/
theorem nativeKappa_value
    (i j : Interpretation NativeGateExamples.theory NativeGateExamples.theory)
    (R : CommAlgCat.{0} ℤ) (s : NativeGateExamples.SortName) (x : R) :
    (nativeKappa i j R).hom.onSort s x = x := by
  rw [nativeKappa, model_eqToHom_apply]
  rfl

/-- Fix the entire original composite state at literal native model endpoints before reading carriers. -/
private noncomputable def nativeCompositeState (R : CommAlgCat.{0} ℤ)
    {P Q W : Presentation ℤ} (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    A ⟶ (modelPullback (j.comp i) R).obj C :=
  (@CategoryStruct.comp (NativeTotal R)
    (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) R))
    (⟨P, A⟩ : NativeTotal R) (⟨Q, B⟩ : NativeTotal R) (⟨W, C⟩ : NativeTotal R)
    (⟨i.arrow, H⟩ : (⟨P, A⟩ : NativeTotal R) ⟶ (⟨Q, B⟩ : NativeTotal R))
    (⟨j.arrow, K⟩ : (⟨Q, B⟩ : NativeTotal R) ⟶ (⟨W, C⟩ : NativeTotal R))).fiber

/-- Fix the whole actual compositor at the literal native functor endpoints before projection. -/
private noncomputable def nativeCompositor (R : CommAlgCat.{0} ℤ)
    {P Q W : Presentation ℤ} (i : Interpretation P Q) (j : Interpretation Q W) :
    (modelPullback j R ⋙ modelPullback i R).toCatHom ⟶
      (modelPullback (j.comp i) R).toCatHom :=
  ((mixedSemantics (𝟭 (Presentation ℤ)) R).mapComp j.arrow.op.toLoc i.arrow.op.toLoc).inv

/-- Fix the unchanged native compositor component at the original native model Hom type. -/
private def nativeCompositorState (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) (C : Models W R) :
    (modelPullback i R).obj ((modelPullback j R).obj C) ⟶
      (modelPullback (j.comp i) R).obj C :=
  unbundledHom (D := Models P R)
    (A := (modelPullback i R).obj ((modelPullback j R).obj C))
    (B := (modelPullback (j.comp i) R).obj C)
    ((nativeCompositor R i j).toNatTrans.app C)

/-- Read the unchanged κ component back in the original native model Hom type. -/
private theorem nativeCompositorState_eq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) (C : Models W R) :
    @Eq ((modelPullback i R).obj ((modelPullback j R).obj C) ⟶
        (modelPullback (j.comp i) R).obj C)
      (nativeCompositorState R i j C)
      ((nativeCompositor R i j).toNatTrans.app C) :=
  unbundledHom_eq (D := Models P R)
    (A := (modelPullback i R).obj ((modelPullback j R).obj C))
    (B := (modelPullback (j.comp i) R).obj C)
    ((nativeCompositor R i j).toNatTrans.app C)

/-- Expose the original first map at the exact actual semantic Hom type, with no local category lets. -/
private def actualState (R : CommAlgCat.{0} ℤ) {P Q : Presentation ℤ}
    (i : Interpretation P Q) (A : Models P R) (B : Models Q R)
    (H : A ⟶ (modelPullback i R).obj B) :
    @Quiver.Hom (((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩) : Type 1)
      (Cat.str ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)).toCategoryStruct.toQuiver
      A (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.obj B) := H

/-- Retain the first-map data identity at its exact actual Hom type. -/
private theorem actualState_eq (R : CommAlgCat.{0} ℤ) {P Q : Presentation ℤ}
    (i : Interpretation P Q) (A : Models P R) (B : Models Q R)
    (H : A ⟶ (modelPullback i R).obj B) :
    @Eq (@Quiver.Hom (((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩) : Type 1)
      (Cat.str ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)).toCategoryStruct.toQuiver
      A (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.obj B))
      (actualState R i A B H) H := rfl

/-- Keep the mapped input identity opaque, without evaluating the actual model action. -/
private theorem actualMappedState_eq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (B : Models Q R) (C : Models W R) (K : B ⟶ (modelPullback j R).obj C) :
    @Eq (@Quiver.Hom (((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩) : Type 1)
      (Cat.str ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)).toCategoryStruct.toQuiver
      (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.obj B)
      (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.obj
        (((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc).toFunctor.obj C)))
      (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.map
        (X := B) (Y := ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc).toFunctor.obj C)
        (actualState R j B C K))
      (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.map
        (X := B) (Y := ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc).toFunctor.obj C) K) :=
  congrArg
    (fun f : @Quiver.Hom (((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩) : Type 1)
        (Cat.str ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩)).toCategoryStruct.toQuiver
        B (((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc).toFunctor.obj C) =>
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.map
        (X := B) (Y := ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc).toFunctor.obj C) f)
    (actualState_eq R j B C K)

/-- The entire original theory action is the native model pullback before maps or objects are projected. -/
private theorem nativeMap_eq (R : CommAlgCat.{0} ℤ)
    {P Q : Presentation ℤ} (i : Interpretation P Q) :
    (mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc =
      (modelPullback i R).toCatHom := rfl

/-- Read the first intermediate object from the accepted whole interpretation-map equality. -/
private theorem pullbackObject_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (_j : Interpretation Q W) (B : Models Q R) :
    HEq (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.obj B) ((modelPullback i R).obj B) :=
  congr_arg_heq
    (fun L : (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩ ⟶ (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩ => L.toFunctor.obj B)
    (nativeMap_eq R i)

/-- Name the exact actual semantic quiver before native metadata is introduced. -/
private abbrev actualHom (R : CommAlgCat.{0} ℤ) (P : Presentation ℤ)
    (A B : (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩) :=
  @Quiver.Hom ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)
    (Cat.str ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)).toCategoryStruct.toQuiver A B

/-- Bridge the unchanged original first state map without evaluating a composite. -/
private theorem originalState_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (_j : Interpretation Q W) (A : Models P R) (B : Models Q R)
    (H : A ⟶ (modelPullback i R).obj B) :
    @HEq (actualHom R P A (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.obj B)) H
      (A ⟶ (modelPullback i R).obj B) H := HEq.rfl

/-- Read the original pulled-back second map through the accepted whole functor equality. -/
private theorem pullbackState_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) (B : Models Q R) (C : Models W R)
    (K : B ⟶ (modelPullback j R).obj C) :
    HEq (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.map
      (X := B) (Y := ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc).toFunctor.obj C) K)
      ((modelPullback i R).map K) :=
  congr_arg_heq
    (fun L : (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩ ⟶ (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩ =>
      L.toFunctor.map (X := B) (Y := ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc).toFunctor.obj C) K)
    (nativeMap_eq R i)

/-- The whole actual compositor source is the original native composite functor. -/
private theorem nativeSourceMap_eq (R : CommAlgCat.{0} ℤ)
    {P Q W : Presentation ℤ} (i : Interpretation P Q) (j : Interpretation Q W) :
    (@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc)) =
      (modelPullback j R ⋙ modelPullback i R).toCatHom := rfl

/-- Read the second intermediate object from the accepted whole compositor-source equality. -/
private theorem iteratedPullbackObject_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) (C : Models W R) :
    HEq (((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc).toFunctor.obj
      (((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc).toFunctor.obj C))
      ((modelPullback i R).obj ((modelPullback j R).obj C)) := by
  have flatten := Cat.Hom.comp_obj ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc)
    ((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc) C
  have normalized := congr_arg_heq
    (fun L : (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩ ⟶ (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩ => L.toFunctor.obj C)
    (nativeSourceMap_eq R i j)
  exact (heq_of_eq flatten).symm.trans normalized

/-- The whole action on the exact bicategorical composite source is the native composite pullback. -/
private theorem nativeCompositeMap_eq (R : CommAlgCat.{0} ℤ)
    {P Q W : Presentation ℤ} (i : Interpretation P Q) (j : Interpretation Q W) :
    (mixedSemantics (𝟭 (Presentation ℤ)) R).map
      (@CategoryStruct.comp (LocallyDiscrete ((Presentation ℤ)ᵒᵖ))
        (@Bicategory.toCategoryStruct (LocallyDiscrete ((Presentation ℤ)ᵒᵖ))
          (@locallyDiscreteBicategory ((Presentation ℤ)ᵒᵖ)
            (@CategoryTheory.Category.opposite (Presentation ℤ)
              (@SHIGURE.SemanticChanges.TensorTheory.instCategoryPresentation ℤ Int.instCommRing))))
        ⟨Opposite.op W⟩ ⟨Opposite.op Q⟩ ⟨Opposite.op P⟩
        j.arrow.op.toLoc i.arrow.op.toLoc) =
      (modelPullback (j.comp i) R).toCatHom := rfl

/-- Read the target object from the accepted whole composite-map equality. -/
private theorem compositePullbackObject_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) (C : Models W R) :
    HEq (((mixedSemantics (𝟭 (Presentation ℤ)) R).map (i.arrow ≫ j.arrow).op.toLoc).toFunctor.obj C)
      ((modelPullback (j.comp i) R).obj C) :=
  congr_arg_heq
    (fun L : (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩ ⟶ (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩ => L.toFunctor.obj C)
    (nativeCompositeMap_eq R i j)

/-- Preserve the native bundled carrier head used by the generic app helper. -/
private theorem canonicalObject_heq (R : CommAlgCat.{0} ℤ) (P : Presentation ℤ)
    (A : Models P R) :
    @HEq ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩) A ((Cat.of (Models P R)) : Type 1) A := HEq.rfl

/-- The entire actual semantic fiber is the original native model category, before any map is projected. -/
private theorem nativeFiber_eq (R : CommAlgCat.{0} ℤ) (P : Presentation ℤ) :
    (mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩ = Cat.of (Models P R) := rfl

/-- Bridge the whole source functor using the two exact Cat Hom carrier types required by app transport. -/
private theorem sourceFunctor_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) :
    @HEq (@Quiver.Hom Cat Cat.instQuiver ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩))
      (@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc) ((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc))
      (@Quiver.Hom Cat Cat.instQuiver (Cat.of (Models W R)) (Cat.of (Models P R)))
      ((modelPullback j R ⋙ modelPullback i R).toCatHom) := HEq.rfl

/-- Bridge the whole raw-base target functor at exact actual and native Cat Hom types. -/
private theorem targetFunctor_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) :
    @HEq (@Quiver.Hom Cat Cat.instQuiver ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩))
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map (i.arrow ≫ j.arrow).op.toLoc)
      (@Quiver.Hom Cat Cat.instQuiver (Cat.of (Models W R)) (Cat.of (Models P R)))
      ((modelPullback (j.comp i) R).toCatHom) := HEq.rfl

/-- Isolate only the whole 2-cell data alias, before applying it to any concrete model. -/
private theorem wholeKappa_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) :
    @HEq
      (@Quiver.Hom
        (@Quiver.Hom Cat Cat.instQuiver
          ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩))
        (@Cat.Hom.instQuiver
          ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩))
        (@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc) ((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc))
        ((mixedSemantics (𝟭 (Presentation ℤ)) R).map (i.arrow ≫ j.arrow).op.toLoc))
      (((mixedSemantics (𝟭 (Presentation ℤ)) R).mapComp j.arrow.op.toLoc i.arrow.op.toLoc).inv)
      ((modelPullback j R ⋙ modelPullback i R).toCatHom ⟶
        (modelPullback (j.comp i) R).toCatHom)
      (nativeCompositor R i j) := HEq.rfl

/-- Obtain the actual κ component solely from opaque whole-cell, source, target and category equalities. -/
private theorem compositorState_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) (C : Models W R) :
    @HEq
      (@Quiver.Hom (((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩) : Type 1) (Cat.str ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)).toCategoryStruct.toQuiver
        (((@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc) ((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc))).toFunctor.obj C) (((mixedSemantics (𝟭 (Presentation ℤ)) R).map (i.arrow ≫ j.arrow).op.toLoc).toFunctor.obj C))
      ((@Cat.Hom₂.toNatTrans ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)
        (@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc) ((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc)) ((mixedSemantics (𝟭 (Presentation ℤ)) R).map (i.arrow ≫ j.arrow).op.toLoc)
        ((mixedSemantics (𝟭 (Presentation ℤ)) R).mapComp j.arrow.op.toLoc i.arrow.op.toLoc).inv).app C)
      (@Quiver.Hom ((Cat.of (Models P R)) : Type 1) (Cat.str (Cat.of (Models P R))).toCategoryStruct.toQuiver
        (((modelPullback j R ⋙ modelPullback i R).toCatHom).toFunctor.obj C) (((modelPullback (j.comp i) R).toCatHom).toFunctor.obj C))
      ((nativeCompositor R i j).toNatTrans.app C) :=
  cell_app_heq (nativeFiber_eq R W) (nativeFiber_eq R P)
    (L := (@CategoryStruct.comp Cat Cat.bicategory.toCategoryStruct
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op W⟩) ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op Q⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)
      ((mixedSemantics (𝟭 (Presentation ℤ)) R).map j.arrow.op.toLoc) ((mixedSemantics (𝟭 (Presentation ℤ)) R).map i.arrow.op.toLoc))) (M := (mixedSemantics (𝟭 (Presentation ℤ)) R).map (i.arrow ≫ j.arrow).op.toLoc)
    (L' := (modelPullback j R ⋙ modelPullback i R).toCatHom)
    (M' := (modelPullback (j.comp i) R).toCatHom)
    (sourceFunctor_heq R i j)
    (targetFunctor_heq R i j)
    (wholeKappa_heq R i j) (canonicalObject_heq R W C)

/-- Compose only accepted actual κ bridges with the opaque native-Hom return identity. -/
private theorem nativeCompositorState_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W) (C : Models W R) :
    HEq (rawCompositorState (mixedSemantics (𝟭 (Presentation ℤ)) R) i.arrow j.arrow C)
      (nativeCompositorState R i j C) := by
  exact ((rawCompositorState_heq (mixedSemantics (𝟭 (Presentation ℤ)) R)
    i.arrow j.arrow C).trans (compositorState_heq R i j C)).trans
      (unbundledHom_heq (D := Models P R)
        (A := (modelPullback i R).obj ((modelPullback j R).obj C))
        (B := (modelPullback (j.comp i) R).obj C)
        ((nativeCompositor R i j).toNatTrans.app C))

/-- Retain the original typed composition formula at the native model endpoints. -/
private theorem composition_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    let F := mixedSemantics (𝟭 (Presentation ℤ)) R
    let actualCategory : Cat.{0,1} := F.obj ⟨Opposite.op P⟩
    let nativeCategory : Cat.{0,1} := Cat.of (Models P R)
    let actualA : actualCategory := A
    let actualB : actualCategory := (F.map i.arrow.op.toLoc).toFunctor.obj B
    let actualX : actualCategory := (F.map i.arrow.op.toLoc).toFunctor.obj
      ((F.map j.arrow.op.toLoc).toFunctor.obj C)
    let actualY : actualCategory := (F.map (i.arrow ≫ j.arrow).op.toLoc).toFunctor.obj C
    let actualH := actualState R i A B H
    let actualK := (F.map i.arrow.op.toLoc).toFunctor.map
      (X := B) (Y := (F.map j.arrow.op.toLoc).toFunctor.obj C)
      (actualState R j B C K)
    let actualκ := rawCompositorState F i.arrow j.arrow C
    let nativeA : nativeCategory := A
    let nativeB : nativeCategory := (modelPullback i R).obj B
    let nativeX : nativeCategory := (modelPullback i R).obj ((modelPullback j R).obj C)
    let nativeY : nativeCategory := (modelPullback (j.comp i) R).obj C
    let nativeH := bundledHom H
    let nativeK := bundledHom ((modelPullback i R).map K)
    let nativeκ := bundledHom (D := Models P R)
      (nativeCompositorState R i j C)
    let actualThreeFactor :=
      @CategoryStruct.comp (actualCategory : Type 1) (Cat.str actualCategory).toCategoryStruct
        actualA actualB actualY actualH
        (@CategoryStruct.comp (actualCategory : Type 1) (Cat.str actualCategory).toCategoryStruct
          actualB actualX actualY actualK actualκ)
    let nativeThreeFactor :=
      @CategoryStruct.comp (nativeCategory : Type 1) (Cat.str nativeCategory).toCategoryStruct
        nativeA nativeB nativeY nativeH
        (@CategoryStruct.comp (nativeCategory : Type 1) (Cat.str nativeCategory).toCategoryStruct
          nativeB nativeX nativeY nativeK nativeκ)
    HEq actualThreeFactor nativeThreeFactor := by
  exact
    let F := mixedSemantics (𝟭 (Presentation ℤ)) R
    let actualCategory : Cat.{0,1} := F.obj ⟨Opposite.op P⟩
    let nativeCategory : Cat.{0,1} := Cat.of (Models P R)
    let actualA : actualCategory := A
    let actualB : actualCategory := (F.map i.arrow.op.toLoc).toFunctor.obj B
    let actualX : actualCategory := (F.map i.arrow.op.toLoc).toFunctor.obj
      ((F.map j.arrow.op.toLoc).toFunctor.obj C)
    let actualY : actualCategory := (F.map (i.arrow ≫ j.arrow).op.toLoc).toFunctor.obj C
    let actualH := actualState R i A B H
    let actualK := (F.map i.arrow.op.toLoc).toFunctor.map
      (X := B) (Y := (F.map j.arrow.op.toLoc).toFunctor.obj C)
      (actualState R j B C K)
    let actualκ := rawCompositorState F i.arrow j.arrow C
    let nativeA : nativeCategory := A
    let nativeB : nativeCategory := (modelPullback i R).obj B
    let nativeX : nativeCategory := (modelPullback i R).obj ((modelPullback j R).obj C)
    let nativeY : nativeCategory := (modelPullback (j.comp i) R).obj C
    let nativeH := bundledHom H
    let nativeK := bundledHom ((modelPullback i R).map K)
    let nativeκ := bundledHom (D := Models P R)
      (nativeCompositorState R i j C)
    let factors :=
      @comp_three_heq actualCategory nativeCategory (nativeFiber_eq R P)
        actualA actualB actualX actualY nativeA nativeB nativeX nativeY
        actualH actualK actualκ nativeH nativeK nativeκ
        (canonicalObject_heq R P A)
        (bundledObject_heq (D := Models P R) (pullbackObject_heq R i j B))
        (bundledObject_heq (D := Models P R) (iteratedPullbackObject_heq R i j C))
        (bundledObject_heq (D := Models P R) (compositePullbackObject_heq R i j C))
        (bundledHom_heq (D := Models P R)
          ((heq_of_eq (actualState_eq R i A B H)).trans
            (originalState_heq R i j A B H)))
        (bundledHom_heq (D := Models P R)
          ((heq_of_eq (actualMappedState_eq R i j B C K)).trans
            (pullbackState_heq R i j B C K)))
        (bundledHom_heq (D := Models P R)
          (nativeCompositorState_heq R i j C))
    factors

/-- Retain the original typed composition formula at the native model endpoints. -/
private theorem actual_composition (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    let F := mixedSemantics (𝟭 (Presentation ℤ)) R
    let actualCategory : Cat.{0,1} := F.obj ⟨Opposite.op P⟩
    let actualA : actualCategory := A
    let actualB : actualCategory := (F.map i.arrow.op.toLoc).toFunctor.obj B
    let actualX : actualCategory := (F.map i.arrow.op.toLoc).toFunctor.obj
      ((F.map j.arrow.op.toLoc).toFunctor.obj C)
    let actualY : actualCategory := (F.map (i.arrow ≫ j.arrow).op.toLoc).toFunctor.obj C
    let actualH := actualState R i A B H
    let actualK := (F.map i.arrow.op.toLoc).toFunctor.map
      (X := B) (Y := (F.map j.arrow.op.toLoc).toFunctor.obj C)
      (actualState R j B C K)
    let actualκ := rawCompositorState F i.arrow j.arrow C
    let actualWholeState := constructedState F i.arrow j.arrow A B C
      actualH (actualState R j B C K)
    let actualThreeFactor :=
      @CategoryStruct.comp (actualCategory : Type 1) (Cat.str actualCategory).toCategoryStruct
        actualA actualB actualY actualH
        (@CategoryStruct.comp (actualCategory : Type 1) (Cat.str actualCategory).toCategoryStruct
          actualB actualX actualY actualK actualκ)
    actualWholeState = actualThreeFactor := by
  exact
    let F := mixedSemantics (𝟭 (Presentation ℤ)) R
    let actualH := actualState R i A B H
    let whole := constructedState_comp F i.arrow j.arrow A B C
      actualH (actualState R j B C K)
    whole

/-- Bridge only the whole original composite state data alias, before using any carrier readout. -/
private theorem compositeState_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    @HEq (@Quiver.Hom (((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩) : Type 1) (Cat.str ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)).toCategoryStruct.toQuiver
      A (((mixedSemantics (𝟭 (Presentation ℤ)) R).map (i.arrow ≫ j.arrow).op.toLoc).toFunctor.obj C))
      (@CategoryStruct.comp (NativeTotal R)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) R))
      (⟨P, A⟩ : NativeTotal R) (⟨Q, B⟩ : NativeTotal R) (⟨W, C⟩ : NativeTotal R)
      (⟨i.arrow, H⟩ : (⟨P, A⟩ : NativeTotal R) ⟶ (⟨Q, B⟩ : NativeTotal R))
      (⟨j.arrow, K⟩ : (⟨Q, B⟩ : NativeTotal R) ⟶ (⟨W, C⟩ : NativeTotal R))).fiber
      (A ⟶ (modelPullback (j.comp i) R).obj C)
      (nativeCompositeState R i j A B C H K) := HEq.rfl

/-- Specialize only the generic congruence, using both accepted input identities as opaque premises. -/
private theorem constructedState_input_eq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    @Eq (@Quiver.Hom (((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩) : Type 1)
      (Cat.str ((mixedSemantics (𝟭 (Presentation ℤ)) R).obj ⟨Opposite.op P⟩)).toCategoryStruct.toQuiver
      A (((mixedSemantics (𝟭 (Presentation ℤ)) R).map (i.arrow ≫ j.arrow).op.toLoc).toFunctor.obj C))
      (constructedState (mixedSemantics (𝟭 (Presentation ℤ)) R)
        i.arrow j.arrow A B C (actualState R i A B H)
        (actualState R j B C K))
      (constructedState (mixedSemantics (𝟭 (Presentation ℤ)) R) i.arrow j.arrow A B C H K) := by
  exact constructedState_congr
    (mixedSemantics (𝟭 (Presentation ℤ)) R) i.arrow j.arrow A B C
    (actualState R i A B H) H (actualState R j B C K) K
    (actualState_eq R i A B H) (actualState_eq R j B C K)

/-- Cross the model type boundary using the accepted whole-state bridge after both opaque identities. -/
private theorem constructedState_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    HEq (constructedState (mixedSemantics (𝟭 (Presentation ℤ)) R)
        i.arrow j.arrow A B C (actualState R i A B H)
        (actualState R j B C K))
      (nativeCompositeState R i j A B C H K) := by
  exact (heq_of_eq ((constructedState_input_eq R i j A B C H K).trans
    (constructedState_eq
      (mixedSemantics (𝟭 (Presentation ℤ)) R) i.arrow j.arrow A B C H K))).trans
    (compositeState_heq R i j A B C H K)

/-- Retain the original typed composition formula at the native model endpoints. -/
private theorem bundled_composition (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    let nativeCategory : Cat.{0,1} := Cat.of (Models P R)
    let nativeA : nativeCategory := A
    let nativeB : nativeCategory := (modelPullback i R).obj B
    let nativeX : nativeCategory := (modelPullback i R).obj ((modelPullback j R).obj C)
    let nativeY : nativeCategory := (modelPullback (j.comp i) R).obj C
    let nativeH := bundledHom H
    let nativeK := bundledHom ((modelPullback i R).map K)
    let nativeκ := bundledHom (D := Models P R)
      (nativeCompositorState R i j C)
    let nativeWholeState := bundledHom (nativeCompositeState R i j A B C H K)
    let nativeThreeFactor :=
      @CategoryStruct.comp (nativeCategory : Type 1) (Cat.str nativeCategory).toCategoryStruct
        nativeA nativeB nativeY nativeH
        (@CategoryStruct.comp (nativeCategory : Type 1) (Cat.str nativeCategory).toCategoryStruct
          nativeB nativeX nativeY nativeK nativeκ)
    nativeWholeState = nativeThreeFactor := by
  have whole := actual_composition R i j A B C H K
  have factors := composition_heq R i j A B C H K
  dsimp only at whole factors
  have bridge := bundledHom_heq (D := Models P R)
    (constructedState_heq R i j A B C H K)
  have finished := eq_of_three_heq bridge whole factors
  exact finished

/-- Retain the original typed composition formula at the native model endpoints. -/
private theorem unbundled_composition (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    let nativeCategory : Cat.{0,1} := Cat.of (Models P R)
    let nativeA : nativeCategory := A
    let nativeB : nativeCategory := (modelPullback i R).obj B
    let nativeX : nativeCategory := (modelPullback i R).obj ((modelPullback j R).obj C)
    let nativeY : nativeCategory := (modelPullback (j.comp i) R).obj C
    let nativeH := bundledHom H
    let nativeK := bundledHom ((modelPullback i R).map K)
    let nativeκ := bundledHom (D := Models P R)
      (nativeCompositorState R i j C)
    let nativeWholeState := bundledHom (nativeCompositeState R i j A B C H K)
    let nativeThreeFactor :=
      @CategoryStruct.comp (nativeCategory : Type 1) (Cat.str nativeCategory).toCategoryStruct
        nativeA nativeB nativeY nativeH
        (@CategoryStruct.comp (nativeCategory : Type 1) (Cat.str nativeCategory).toCategoryStruct
          nativeB nativeX nativeY nativeK nativeκ)
    @Eq (A ⟶ (modelPullback (j.comp i) R).obj C) nativeWholeState nativeThreeFactor := by
  have bundled := bundled_composition R i j A B C H K
  dsimp only at bundled
  have ordinary := unbundled_eq (D := Models P R)
    (A := A) (B := (modelPullback (j.comp i) R).obj C) bundled
  exact ordinary

/-- The original whole-state equality, with every final transport fixed in the original model category. -/
private theorem native_composition (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    nativeCompositeState R i j A B C H K =
      H ≫ (modelPullback i R).map K ≫ (nativeCompositor R i j).toNatTrans.app C := by
  have ordinary := unbundled_composition R i j A B C H K
  dsimp only at ordinary
  have wholeDataEq := unbundled_eq (D := Models P R)
    (A := A) (B := (modelPullback (j.comp i) R).obj C)
    (bundledHom_eq (D := Models P R)
      (A := A) (B := (modelPullback (j.comp i) R).obj C)
      (nativeCompositeState R i j A B C H K))
  have typedComp := bundled_comp_three (D := Models P R)
    (A := A) (B := (modelPullback i R).obj B)
    (X := (modelPullback i R).obj ((modelPullback j R).obj C))
    (Y := (modelPullback (j.comp i) R).obj C)
    H ((modelPullback i R).map K) (nativeCompositorState R i j C)
  have typedResult := wholeDataEq.symm.trans (ordinary.trans typedComp)
  have rawKappaEq := nativeCompositorState_eq R i j C
  have originalComp := congrArg
    (fun κ : (modelPullback i R).obj ((modelPullback j R).obj C) ⟶
        (modelPullback (j.comp i) R).obj C => H ≫ (modelPullback i R).map K ≫ κ)
    rawKappaEq
  exact typedResult.trans originalComp

/-- Retain the whole Cat compositor equality. -/
private theorem wholeCompositor_eq (R : CommAlgCat.{0} ℤ)
    {P Q W : Presentation ℤ} (i : Interpretation P Q) (j : Interpretation Q W) :
    ((mixedSemantics (𝟭 (Presentation ℤ)) R).mapComp j.arrow.op.toLoc i.arrow.op.toLoc).inv =
      eqToHom (Cat.ext (modelPullback_comp i j R)) := by
  simp only [Functor.toPseudoFunctor'_mapComp, eqToIso.inv]

/-- Read the accepted whole compositor equality at those literal native endpoints. -/
private theorem nativeCompositor_eq (R : CommAlgCat.{0} ℤ)
    {P Q W : Presentation ℤ} (i : Interpretation P Q) (j : Interpretation Q W) :
    nativeCompositor R i j = eqToHom (Cat.ext (modelPullback_comp i j R)) :=
  wholeCompositor_eq R i j

/-- Both middle terms now use the literal native category before the component is read. -/
private theorem nativeCompositor_component (R : CommAlgCat.{0} ℤ)
    {P Q W : Presentation ℤ} (i : Interpretation P Q) (j : Interpretation Q W) (C : Models W R) :
    (nativeCompositor R i j).toNatTrans.app C =
      eqToHom (Functor.congr_obj (modelPullback_comp i j R) C) :=
  (congrArg
    (fun η : ((modelPullback j R ⋙ modelPullback i R).toCatHom ⟶
        (modelPullback (j.comp i) R).toCatHom) => η.toNatTrans.app C)
    (nativeCompositor_eq R i j)).trans
      (eqToHom_functor_app (modelPullback j R ⋙ modelPullback i R)
        (modelPullback (j.comp i) R) (modelPullback_comp i j R) C)

/-- Read the original total-state law at every native model and retain its actual κ comparison. -/
private theorem original_state_comp (R : CommAlgCat.{0} ℤ)
    {P Q W : Presentation ℤ} (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    nativeCompositeState R i j A B C H K =
      H ≫ (modelPullback i R).map K ≫
        eqToHom (Functor.congr_obj (modelPullback_comp i j R) C) := by
  have nativeComponent := unbundled_eq (D := Models P R)
    (A := (modelPullback i R).obj ((modelPullback j R).obj C))
    (B := (modelPullback (j.comp i) R).obj C)
    (nativeCompositor_component R i j C)
  exact (native_composition R i j A B C H K).trans
    (congrArg
      (fun κ : (modelPullback i R).obj ((modelPullback j R).obj C) ⟶
          (modelPullback (j.comp i) R).obj C => H ≫ (modelPullback i R).map K ≫ κ)
      nativeComponent)

/-- An equality of whole native model arrows preserves each original carrier readout. -/
private theorem modelHom_value_congr (R : CommAlgCat.{0} ℤ) {P : Presentation ℤ}
    {A B : Models P R} {f g : A ⟶ B} (whole : f = g)
    (s : P.signature.SortType) (x : A.obj.carrier s) :
    f.hom.onSort s x = g.hom.onSort s x :=
  congrArg (fun h : A ⟶ B => h.hom.onSort s x) whole

/-- Read ordinary native composition at one sort while all model objects and arrows remain variables. -/
private theorem modelHom_comp_value (R : CommAlgCat.{0} ℤ) {P : Presentation ℤ}
    {M N V : Models P R} (f : M ⟶ N) (g : N ⟶ V)
    (s : P.signature.SortType) (x : M.obj.carrier s) :
    (f ≫ g).hom.onSort s x = g.hom.onSort s (f.hom.onSort s x) := rfl

/-- Read a native reduct map at the translated sort before supplying any concrete model. -/
private theorem modelPullback_map_value (R : CommAlgCat.{0} ℤ) {P Q : Presentation ℤ}
    (i : Interpretation P Q) {M N : Models Q R} (f : M ⟶ N)
    (s : P.signature.SortType) (x : M.obj.carrier (i.onSort s)) :
    ((modelPullback i R).map f).hom.onSort s x = f.hom.onSort (i.onSort s) x := rfl

/-- Apply the proved whole state equality at fixed native endpoints, retaining the actual κ. -/
private theorem original_state_comp_value (R : CommAlgCat.{0} ℤ)
    (i j : Interpretation NativeGateExamples.theory NativeGateExamples.theory)
    (H : NativeGateExamples.model R ⟶ (modelPullback i R).obj (NativeGateExamples.model R))
    (K : NativeGateExamples.model R ⟶ (modelPullback j R).obj (NativeGateExamples.model R))
    (state : NativeGateExamples.model R ⟶
      (modelPullback (j.comp i) R).obj (NativeGateExamples.model R))
    (whole : state = H ≫ (modelPullback i R).map K ≫ nativeKappa i j R)
    (s : NativeGateExamples.SortName) (x : R) :
    state.hom.onSort s x =
      (nativeKappa i j R).hom.onSort s (K.hom.onSort (i.onSort s) (H.hom.onSort s x)) := by
  have wholeValue := modelHom_value_congr R whole s x
  have outerValue := modelHom_comp_value R H
    ((modelPullback i R).map K ≫ nativeKappa i j R) s x
  have innerValue := modelHom_comp_value R ((modelPullback i R).map K)
    (nativeKappa i j R) s (H.hom.onSort s x)
  have pulledValue := modelPullback_map_value R i K s (H.hom.onSort s x)
  have finalValue := congrArg
    (fun y => (nativeKappa i j R).hom.onSort s y) pulledValue
  exact wholeValue.trans (outerValue.trans (innerValue.trans finalValue))

/-- An integral value in the actual target carrier of the two-stage native pullback. -/
noncomputable def twoStepPoint (n : ℤ) :
    (((mixedSemantics (𝟭 (Presentation ℤ)) scalars).map
      (change scalars 2 3 ≫ change scalars 5 7).base.op.toLoc).toFunctor.obj
      (totalModel scalars).fiber).obj.carrier (some false) := n

/-- An integral value in the actual target carrier of the three-stage native pullback. -/
noncomputable def threeStepPoint (n : ℤ) :
    (((mixedSemantics (𝟭 (Presentation ℤ)) scalars).map
      ((change scalars 2 3 ≫ change scalars 5 7) ≫ change scalars 11 13).base.op.toLoc).toFunctor.obj
      (totalModel scalars).fiber).obj.carrier (some false) := n

/-- Read the first raw state component through the completed whole native Hom readout. -/
private theorem rawSwap_false_value (R : CommAlgCat.{0} ℤ) (a b x : R) :
    (rawSwap R a b).toModelHom.hom.onSort (some false) x = a • x := by
  have value := LinearMap.congr_fun
    (PrimitiveModelMap.toModelHom_onSort (rawSwap R a b) (some false)) x
  change _ = (a • (LinearMap.id : R →ₗ[R] R)) x at value
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using value

/-- Read the exchanged second raw component while the coefficient algebra remains variable. -/
private theorem rawSwap_true_value (R : CommAlgCat.{0} ℤ) (a b x : R) :
    (rawSwap R a b).toModelHom.hom.onSort (some true) x = b • x := by
  have value := LinearMap.congr_fun
    (PrimitiveModelMap.toModelHom_onSort (rawSwap R a b) (some true)) x
  change _ = (b • (LinearMap.id : R →ₗ[R] R)) x at value
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using value

/-- Read the translated scalar composite before supplying any particular κ or output carrier. -/
private theorem scalarComposite_map (R : CommAlgCat.{0} ℤ) {T : Type} (f : R → T)
    (a b c d x : R) :
    f ((rawSwap R c d).toModelHom.hom.onSort (swap.onSort (some false))
        ((rawSwap R a b).toModelHom.hom.onSort (some false) x)) =
      f (d • (a • x)) := by
  have first := rawSwap_false_value R a b x
  have second := rawSwap_true_value R c d
    ((rawSwap R a b).toModelHom.hom.onSort (some false) x)
  have middle := second.trans (congrArg (fun y : R => d • y) first)
  have index : swap.onSort (some false) = some true := rfl
  have translated := congrArg
    (fun s : NativeGateExamples.SortName => (show R from
      (rawSwap R c d).toModelHom.hom.onSort s
        ((rawSwap R a b).toModelHom.hom.onSort (some false) x))) index
  exact congrArg f (translated.trans middle)

/-- Retain the displayed original composite and the exact raw constructors as whole arrows. -/
private theorem two_wholeComposite :
    change scalars 2 3 ≫ change scalars 5 7 = (@CategoryStruct.comp (NativeTotal scalars)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) scalars))
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨swap.arrow, (rawSwap scalars 2 3).toModelHom⟩ :
        (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶
          (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))
      (⟨swap.arrow, (rawSwap scalars 5 7).toModelHom⟩ :
        (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶
          (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))) := rfl

/-- Read equality of the original whole arrows with the exact canonical raw composite on the right. -/
private theorem two_proposition :
    (HEq
      ((@CategoryStruct.comp (NativeTotal scalars)
        (inferInstance : CategoryStruct (NativeTotal scalars))
        (totalModel scalars) (totalModel scalars) (totalModel scalars)
        (change scalars 2 3) (change scalars 5 7)).fiber.hom.onSort (some false) (1 : ℤ))
      (14 : ℤ)) =
    (HEq ((@CategoryStruct.comp (NativeTotal scalars)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) scalars))
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨swap.arrow, (rawSwap scalars 2 3).toModelHom⟩ :
        (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶
          (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))
      (⟨swap.arrow, (rawSwap scalars 5 7).toModelHom⟩ :
        (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶
          (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))).fiber.hom.onSort (some false) (1 : ℤ)) (14 : ℤ)) :=
  congrArg
    (fun f : totalModel scalars ⟶ totalModel scalars =>
      HEq (f.fiber.hom.onSort (some false) (1 : ℤ)) (14 : ℤ)) two_wholeComposite

/-- Normalize the original whole state at native model Hom type before any sort projection. -/
private theorem rawState_eq_native (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    @Eq (A ⟶ (modelPullback (j.comp i) R).obj C)
      (@CategoryStruct.comp (NativeTotal R)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) R))
      (⟨P, A⟩ : NativeTotal R) (⟨Q, B⟩ : NativeTotal R) (⟨W, C⟩ : NativeTotal R)
      (⟨i.arrow, H⟩ : (⟨P, A⟩ : NativeTotal R) ⟶ (⟨Q, B⟩ : NativeTotal R))
      (⟨j.arrow, K⟩ : (⟨Q, B⟩ : NativeTotal R) ⟶ (⟨W, C⟩ : NativeTotal R))).fiber
      (nativeCompositeState R i j A B C H K) :=
  eq_of_heq (compositeState_heq R i j A B C H K)

/-- Read the normalized whole state through the already proved native model evaluation. -/
private theorem rawState_value_heq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C)
    (s : P.signature.SortType) (x : A.obj.carrier s) :
    HEq (((@CategoryStruct.comp (NativeTotal R)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) R))
      (⟨P, A⟩ : NativeTotal R) (⟨Q, B⟩ : NativeTotal R) (⟨W, C⟩ : NativeTotal R)
      (⟨i.arrow, H⟩ : (⟨P, A⟩ : NativeTotal R) ⟶ (⟨Q, B⟩ : NativeTotal R))
      (⟨j.arrow, K⟩ : (⟨Q, B⟩ : NativeTotal R) ⟶ (⟨W, C⟩ : NativeTotal R))).fiber).hom.onSort s x)
      ((nativeCompositeState R i j A B C H K).hom.onSort s x) :=
  heq_of_eq (modelHom_value_congr R (rawState_eq_native R i j A B C H K) s x)

/-- Close the whole two-stage state while all four scalar coefficients remain variables. -/
private theorem scalar_wholeState (R : CommAlgCat.{0} ℤ) (a b c d : R) :
    nativeCompositeState R swap swap
      (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
      (rawSwap R a b).toModelHom (rawSwap R c d).toModelHom =
      (rawSwap R a b).toModelHom ≫ (modelPullback swap R).map (rawSwap R c d).toModelHom ≫
        nativeKappa swap swap R :=
  original_state_comp R swap swap
    (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
    (rawSwap R a b).toModelHom (rawSwap R c d).toModelHom

/-- Evaluate that whole state at its original exchanged middle sort before fixing coefficients. -/
private theorem scalar_stateValue (R : CommAlgCat.{0} ℤ) (a b c d x : R) :
    (nativeCompositeState R swap swap
      (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
      (rawSwap R a b).toModelHom (rawSwap R c d).toModelHom).hom.onSort (some false) x =
      (nativeKappa swap swap R).hom.onSort (some false)
        ((rawSwap R c d).toModelHom.hom.onSort (swap.onSort (some false))
          ((rawSwap R a b).toModelHom.hom.onSort (some false) x)) :=
  original_state_comp_value R swap swap (rawSwap R a b).toModelHom
    (rawSwap R c d).toModelHom _ (scalar_wholeState R a b c d) (some false) x

/-- Retain the actual native κ at the raw input, then compute only the scalar function. -/
private theorem scalar_nativeValue (R : CommAlgCat.{0} ℤ) (a b c d x : R) :
    HEq ((nativeCompositeState R swap swap
      (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
      (rawSwap R a b).toModelHom (rawSwap R c d).toModelHom).hom.onSort (some false) x)
      (d • (a • x) : R) := by
  have actualKappa := nativeKappa_value swap swap R (some false)
    ((rawSwap R c d).toModelHom.hom.onSort (swap.onSort (some false))
      ((rawSwap R a b).toModelHom.hom.onSort (some false) x))
  have scalarMiddle := scalarComposite_map R (T := R) (fun y : R => y) a b c d x
  exact heq_of_eq ((scalar_stateValue R a b c d x).trans
    (actualKappa.trans scalarMiddle))

/-- Evaluate the original constructed state with the exact constructor and category heads of the general readout. -/
private theorem scalar_constructedValue (R : CommAlgCat.{0} ℤ) (a b c d x : R) :
    HEq (((@CategoryStruct.comp (NativeTotal R)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) R))
      (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R)
      (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R)
      (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R)
      (⟨swap.arrow, (rawSwap R a b).toModelHom⟩ :
        (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R) ⟶
          (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R))
      (⟨swap.arrow, (rawSwap R c d).toModelHom⟩ :
        (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R) ⟶
          (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R))).fiber).hom.onSort
        (some false) x) (d • (a • x) : R) :=
  (rawState_value_heq R swap swap
    (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
    (rawSwap R a b).toModelHom (rawSwap R c d).toModelHom (some false) x).trans
      (scalar_nativeValue R a b c d x)

/-- Specialize the original raw-state formula while retaining its exact constructor and category heads. -/
private theorem two_constructedValue :
    HEq (((@CategoryStruct.comp (NativeTotal scalars)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) scalars))
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨swap.arrow, (rawSwap scalars 2 3).toModelHom⟩ :
        (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶
          (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))
      (⟨swap.arrow, (rawSwap scalars 5 7).toModelHom⟩ :
        (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶
          (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))).fiber).hom.onSort
        (some false) (1 : ℤ)) (14 : ℤ) := by
  have arithmetic : (7 : ℤ) • ((2 : ℤ) • (1 : ℤ)) = (14 : ℤ) := by norm_num
  exact (scalar_constructedValue scalars 2 3 5 7 (1 : ℤ)).trans (heq_of_eq arithmetic)

/-- The actual total composite uses the component at the translated middle sort: seven after two. -/
theorem two_step_false_value :
    ((change scalars 2 3 ≫ change scalars 5 7).fiber.hom.onSort (some false)) (1 : ℤ) =
      twoStepPoint 14 :=
  eq_of_heq (show HEq
    ((change scalars 2 3 ≫ change scalars 5 7).fiber.hom.onSort (some false) (1 : ℤ))
    (twoStepPoint 14) from Eq.mpr two_proposition two_constructedValue)

/-- Reading the other middle component would give ten and is rejected by the same actual composite. -/
theorem wrong_middle_sort_rejected :
    ((change scalars 2 3 ≫ change scalars 5 7).fiber.hom.onSort (some false)) (1 : ℤ) ≠
      twoStepPoint 10 := by
  rw [two_step_false_value]
  change (14 : ℤ) ≠ 10
  norm_num


/-- Keep the first two original raw state maps at their exact native endpoints before a third stage. -/
private noncomputable def firstPairState (R : CommAlgCat.{0} ℤ) (a b c d : R) :
    NativeGateExamples.model R ⟶
      (modelPullback (swap.comp swap) R).obj (NativeGateExamples.model R) :=
  nativeCompositeState R swap swap
    (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
    (rawSwap R a b).toModelHom (rawSwap R c d).toModelHom

/-- The first pair retains its actual κ and reads the exchanged middle coefficient. -/
private theorem firstPairState_value (R : CommAlgCat.{0} ℤ) (a b c d x : R) :
    (firstPairState R a b c d).hom.onSort (some false) x = d • (a • x) :=
  eq_of_heq (scalar_nativeValue R a b c d x)

/-- The third original state map uses the completed native whole-composition theorem. -/
private theorem third_wholeState (R : CommAlgCat.{0} ℤ) (a b c d e f : R) :
    nativeCompositeState R (swap.comp swap) swap
      (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
      (firstPairState R a b c d) (rawSwap R e f).toModelHom =
      firstPairState R a b c d ≫
        (modelPullback (swap.comp swap) R).map (rawSwap R e f).toModelHom ≫
          nativeKappa (swap.comp swap) swap R :=
  original_state_comp R (swap.comp swap) swap
    (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
    (firstPairState R a b c d) (rawSwap R e f).toModelHom

/-- Read the third whole state before any coefficient or input becomes a concrete integer. -/
private theorem third_stateValue (R : CommAlgCat.{0} ℤ) (a b c d e f x : R) :
    (nativeCompositeState R (swap.comp swap) swap
      (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
      (firstPairState R a b c d) (rawSwap R e f).toModelHom).hom.onSort (some false) x =
      (nativeKappa (swap.comp swap) swap R).hom.onSort (some false)
        ((rawSwap R e f).toModelHom.hom.onSort ((swap.comp swap).onSort (some false))
          ((firstPairState R a b c d).hom.onSort (some false) x)) :=
  original_state_comp_value R (swap.comp swap) swap
    (firstPairState R a b c d) (rawSwap R e f).toModelHom _
    (third_wholeState R a b c d e f) (some false) x

/-- Read the real second κ at its raw input and keep the first κ through the first-pair theorem. -/
private theorem third_nativeValue (R : CommAlgCat.{0} ℤ) (a b c d e f x : R) :
    HEq ((nativeCompositeState R (swap.comp swap) swap
      (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
      (firstPairState R a b c d) (rawSwap R e f).toModelHom).hom.onSort (some false) x)
      (e • (d • (a • x)) : R) := by
  have actualKappa := nativeKappa_value (swap.comp swap) swap R (some false)
    ((rawSwap R e f).toModelHom.hom.onSort ((swap.comp swap).onSort (some false))
      ((firstPairState R a b c d).hom.onSort (some false) x))
  have index : (swap.comp swap).onSort (some false) = some false := rfl
  have translated := congrArg
    (fun s : NativeGateExamples.SortName => (show R from
      (rawSwap R e f).toModelHom.hom.onSort s
        ((firstPairState R a b c d).hom.onSort (some false) x))) index
  have lastValue := rawSwap_false_value R e f
    ((firstPairState R a b c d).hom.onSort (some false) x)
  have firstValue := firstPairState_value R a b c d x
  have scalarMiddle := translated.trans
    (lastValue.trans (congrArg (fun y : R => e • y) firstValue))
  exact heq_of_eq ((third_stateValue R a b c d e f x).trans
    (actualKappa.trans scalarMiddle))

/-- Retain all three original stages as exact raw constructors before taking their integral instance. -/
private theorem third_constructedValue (R : CommAlgCat.{0} ℤ) (a b c d e f x : R) :
    HEq ((@CategoryStruct.comp (NativeTotal R)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) R))
      (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R) (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R) (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R)
      (⟨(swap.comp swap).arrow, firstPairState R a b c d⟩ : (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R) ⟶ (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R))
      (⟨swap.arrow, (rawSwap R e f).toModelHom⟩ : (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R) ⟶ (⟨NativeGateExamples.theory, NativeGateExamples.model R⟩ : NativeTotal R))).fiber.hom.onSort (some false) x) (e • (d • (a • x)) : R) :=
  (rawState_value_heq R (swap.comp swap) swap
    (NativeGateExamples.model R) (NativeGateExamples.model R) (NativeGateExamples.model R)
    (firstPairState R a b c d) (rawSwap R e f).toModelHom (some false) x).trans
      (third_nativeValue R a b c d e f x)

/-- Integer specialization of the closed three-stage state keeps the native scalar product. -/
private theorem third_integralValue :
    HEq ((@CategoryStruct.comp (NativeTotal scalars)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) scalars))
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨(swap.comp swap).arrow, firstPairState scalars 2 3 5 7⟩ : (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶ (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))
      (⟨swap.arrow, (rawSwap scalars 11 13).toModelHom⟩ : (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶ (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))).fiber.hom.onSort (some false) (1 : ℤ)) (154 : ℤ) := by
  have arithmetic : (11 : ℤ) • ((7 : ℤ) • ((2 : ℤ) • (1 : ℤ))) = (154 : ℤ) := by norm_num
  exact (third_constructedValue scalars 2 3 5 7 11 13 (1 : ℤ)).trans (heq_of_eq arithmetic)

/-- Recover a whole constructed composite before substituting any concrete theory, models or states. -/
private theorem nativeCompositeArrow_eq (R : CommAlgCat.{0} ℤ) {P Q W : Presentation ℤ}
    (i : Interpretation P Q) (j : Interpretation Q W)
    (A : Models P R) (B : Models Q R) (C : Models W R)
    (H : A ⟶ (modelPullback i R).obj B) (K : B ⟶ (modelPullback j R).obj C) :
    (@CategoryStruct.comp (NativeTotal R)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) R))
      (⟨P, A⟩ : NativeTotal R) (⟨Q, B⟩ : NativeTotal R) (⟨W, C⟩ : NativeTotal R)
      (⟨i.arrow, H⟩ : (⟨P, A⟩ : NativeTotal R) ⟶ (⟨Q, B⟩ : NativeTotal R))
      (⟨j.arrow, K⟩ : (⟨Q, B⟩ : NativeTotal R) ⟶ (⟨W, C⟩ : NativeTotal R))) =
      (⟨(j.comp i).arrow, nativeCompositeState R i j A B C H K⟩ :
        (⟨P, A⟩ : NativeTotal R) ⟶ (⟨W, C⟩ : NativeTotal R)) := rfl

/-- Equality is taken at the original whole three-stage arrow before any dependent carrier readout. -/
private theorem third_wholeComposite :
    (change scalars 2 3 ≫ change scalars 5 7) ≫ change scalars 11 13 =
      (@CategoryStruct.comp (NativeTotal scalars)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) scalars))
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨(swap.comp swap).arrow, firstPairState scalars 2 3 5 7⟩ : (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶ (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))
      (⟨swap.arrow, (rawSwap scalars 11 13).toModelHom⟩ : (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶ (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))) := by
  have first := two_wholeComposite.trans
    (nativeCompositeArrow_eq scalars swap swap
      (NativeGateExamples.model scalars) (NativeGateExamples.model scalars) (NativeGateExamples.model scalars)
      (rawSwap scalars 2 3).toModelHom (rawSwap scalars 5 7).toModelHom)
  exact congrArg
    (fun h : totalModel scalars ⟶ totalModel scalars => h ≫ change scalars 11 13) first

/-- Transport the same original carrier predicate along equality of the entire three-stage arrow. -/
private theorem third_proposition :
    (HEq (((change scalars 2 3 ≫ change scalars 5 7) ≫ change scalars 11 13).fiber.hom.onSort
      (some false) (1 : ℤ)) (154 : ℤ)) =
    (HEq ((@CategoryStruct.comp (NativeTotal scalars)
      (Pseudofunctor.CoGrothendieck.categoryStruct (F := mixedSemantics (𝟭 (Presentation ℤ)) scalars))
      (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars)
      (⟨(swap.comp swap).arrow, firstPairState scalars 2 3 5 7⟩ : (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶ (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))
      (⟨swap.arrow, (rawSwap scalars 11 13).toModelHom⟩ : (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars) ⟶ (⟨NativeGateExamples.theory, NativeGateExamples.model scalars⟩ : NativeTotal scalars))).fiber.hom.onSort (some false) (1 : ℤ)) (154 : ℤ)) :=
  congrArg
    (fun h : totalModel scalars ⟶ totalModel scalars =>
      HEq (h.fiber.hom.onSort (some false) (1 : ℤ)) (154 : ℤ)) third_wholeComposite

/-- Three actual stages retain both κ comparisons and give the original translated scalar product. -/
theorem three_step_false_value :
    (((change scalars 2 3 ≫ change scalars 5 7) ≫ change scalars 11 13).fiber.hom.onSort
      (some false)) (1 : ℤ) = threeStepPoint 154 :=
  eq_of_heq (show HEq
    (((change scalars 2 3 ≫ change scalars 5 7) ≫ change scalars 11 13).fiber.hom.onSort
      (some false) (1 : ℤ)) (threeStepPoint 154) from Eq.mpr third_proposition third_integralValue)

/-- The second parenthesization is the same whole native total arrow, not just the same scalar answer. -/
theorem three_step_whole_assoc :
    (change scalars 2 3 ≫ change scalars 5 7) ≫ change scalars 11 13 =
      change scalars 2 3 ≫ change scalars 5 7 ≫ change scalars 11 13 := Category.assoc _ _ _

/-- Actual all-theory mixed recovery returns the same original raw maps and index. -/
theorem mixedObject_whole_recovered (R : CommAlgCat.{0} ℤ) (a b : R) :
    TotalMixedObject.ofArrow (mixedObject R a b).toArrow = mixedObject R a b :=
  TotalMixedObject.ofArrow_toArrow _

end SHIGURE.SemanticChanges.TensorTheory.MixedExamples
