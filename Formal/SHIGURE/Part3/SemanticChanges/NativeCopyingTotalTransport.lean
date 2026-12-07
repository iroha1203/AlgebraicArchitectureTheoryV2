import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingPrimitiveTotalArrows
import Formal.SHIGURE.Part3.SemanticChanges.TotalModificationTransport

/-! # Coefficient and supported-context transport of original copying arrows

The actual total functors retain every original state arrow and comparison.
The native state readouts identify their original component functors and
interchange cells before projecting the primitive carrier maps.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- Project whole-arrow recovery while its total semantics remains abstract. -/
private theorem arrow_state_heq {F : TheorySemantics.{j,h,u+1,u+1} J}
    {a b : Arrow (TotalCategory F)} (same : a = b) : HEq a.hom.fiber b.hom.fiber := by
  cases same
  rfl

/-- Read the existing total state formula before substituting the native sheaf family. -/
private theorem change_state {F G : TheorySemantics.{j,h,u+1,u+1} J} (α : F ⟶ G)
    {X Y : TotalCategory F} (f : X ⟶ Y) :
    HEq ((Pseudofunctor.CoGrothendieck.map α).map f).fiber
      (@CategoryStruct.comp (G.obj (.mk (op X.base)))
        (G.obj (.mk (op X.base))).str.toCategoryStruct _ _ _
        ((α.app (.mk (op X.base))).toFunctor.map f.fiber)
        ((Cat.Hom.toNatIso (α.naturality f.base.op.toLoc)).hom.app Y.fiber)) := HEq.rfl

/-- The whole mapped Arrow isomorphism, typed while both total categories are abstract. -/
private def transportedArrowIso {F G : TheorySemantics.{j,h,u+1,u+1} J}
    (L : TotalCategory F ⥤ TotalCategory G)
    {a a' : Arrow (TotalCategory F)} {b b' : Arrow (TotalCategory G)}
    (ea : b = L.mapArrow.obj a) (eb : b' = L.mapArrow.obj a')
    (c : TotalComparison F a.hom a'.hom) : b ≅ b' :=
  eqToIso ea ≪≫ L.mapArrow.mapIso c.toArrowIso ≪≫ (eqToIso eb).symm

/-- Transport the already complete independent comparisons along an actual total functor.
Endpoint readback uses whole-arrow equalities; no new component-square premise is supplied. -/
private def transportComparison {F G : TheorySemantics.{j,h,u+1,u+1} J}
    (L : TotalCategory F ⥤ TotalCategory G)
    {a a' : Arrow (TotalCategory F)} {b b' : Arrow (TotalCategory G)}
    (ea : b = L.mapArrow.obj a) (eb : b' = L.mapArrow.obj a')
    (c : TotalComparison F a.hom a'.hom) : TotalComparison G b.hom b'.hom :=
  TotalComparison.ofArrowIso (transportedArrowIso L ea eb c)

/-- Reconstructing the transported independent data retains the entire mapped Arrow isomorphism. -/
private theorem transportComparison_actual {F G : TheorySemantics.{j,h,u+1,u+1} J}
    (L : TotalCategory F ⥤ TotalCategory G)
    {a a' : Arrow (TotalCategory F)} {b b' : Arrow (TotalCategory G)}
    (ea : b = L.mapArrow.obj a) (eb : b' = L.mapArrow.obj a')
    (c : TotalComparison F a.hom a'.hom) :
    (transportComparison L ea eb c).toArrowIso = transportedArrowIso L ea eb c :=
  TotalComparison.toArrowIso_ofArrowIso _

/-- Fix the actual family transformation at the whole native model-row types before any fiber projection. -/
private def coefficientNative (U : D.ClosedContextFamily) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) :
    (D.copyingModels U R).toPseudoFunctor' ⟶ (D.copyingModels U S).toPseudoFunctor' :=
  (D.copyingContextFamily U).map b.toLoc

/-- Actual native coefficient change, including its full constructed interchange χ. -/
def coefficientTotal (U : D.ClosedContextFamily) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) :
    TotalCategory (D.copyingModels U R).toPseudoFunctor' ⥤
      TotalCategory (D.copyingModels U S).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map (coefficientNative D U b)

/-- The native coefficient functor transports the original raw H through whole-arrow readback. -/
def coefficientRaw (U : D.ClosedContextFamily) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    (X : RawChange D U R) : RawChange D U S :=
  ofArrow D U S ((coefficientTotal D U b).mapArrow.obj (toArrow D U R X))

/-- Every changed raw H evaluates to the exact full actual coefficient image. -/
theorem coefficientRaw_arrow (U : D.ClosedContextFamily) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    (X : RawChange D U R) :
    toArrow D U S (coefficientRaw D U b X) =
      (coefficientTotal D U b).mapArrow.obj (toArrow D U R X) := toArrow_ofArrow D U S _

/-- Construct a total arrow while its theory row and native state Hom remain abstract. -/
private def literalArrow (F : TheorySemantics.{j,h,u+1,u+1} J)
    (sourceIndex targetIndex : J) (v : sourceIndex ⟶ targetIndex)
    (A : F.obj ⟨op sourceIndex⟩) (B : F.obj ⟨op targetIndex⟩)
    (f : A ⟶ (F.map v.op.toLoc).toFunctor.obj B) : Arrow (TotalCategory F) :=
  Arrow.mk (show (⟨sourceIndex,A⟩ : TotalCategory F) ⟶ ⟨targetIndex,B⟩ from ⟨v,f⟩)

/-- Fix the actual total coefficient functor before projecting any concrete native state. -/
private theorem coefficientTotal_whole_eq (U : D.ClosedContextFamily)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) :
    coefficientTotal D U b = Pseudofunctor.CoGrothendieck.map (coefficientNative D U b) := rfl

/-- Whole functor and input-arrow equalities determine the entire mapped arrow. -/
private theorem whole_mapped_arrow_eq {C E : Type*} [Category* C] [Category* E]
    (L L' : C ⥤ E) (sameL : L = L') {a a' : Arrow C} (sameA : a = a') :
    L.mapArrow.obj a = L'.mapArrow.obj a' := by
  cases sameL
  cases sameA
  rfl

/-- The abstract literal arrow reads the original component map followed by its naturality cell. -/
private theorem literal_map_state {F G : TheorySemantics.{j,h,u+1,u+1} J} (α : F ⟶ G)
    (sourceIndex targetIndex : J) (v : sourceIndex ⟶ targetIndex)
    (A : F.obj ⟨op sourceIndex⟩) (B : F.obj ⟨op targetIndex⟩)
    (f : A ⟶ (F.map v.op.toLoc).toFunctor.obj B) :
    HEq ((Pseudofunctor.CoGrothendieck.map α).mapArrow.obj
      (literalArrow F sourceIndex targetIndex v A B f)).hom.fiber
      (@CategoryStruct.comp (G.obj ⟨op sourceIndex⟩) (G.obj ⟨op sourceIndex⟩).str.toCategoryStruct _ _ _
        ((α.app ⟨op sourceIndex⟩).toFunctor.map f)
        ((Cat.Hom.toNatIso (α.naturality v.op.toLoc)).hom.app B)) :=
  change_state α (show (⟨sourceIndex,A⟩ : TotalCategory F) ⟶ ⟨targetIndex,B⟩ from ⟨v,f⟩)

universe cb cbh

/-- View the original independent models and H in the assembled native coefficient row. -/
private def familyArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (sourceIndex targetIndex : J) (v : sourceIndex ⟶ targetIndex)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val sourceIndex)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val targetIndex)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (U.property.representative v).restrictedInterpretation A B) :
    Arrow (TotalCategory ((D.copyingContextFamily U).obj ⟨R⟩)) :=
  literalArrow ((D.copyingContextFamily U).obj ⟨R⟩) sourceIndex targetIndex v A B H.toModelHom

/-- The assembled whole input arrow retains exactly the original primitive H. -/
private theorem familyArrow_eq (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (sourceIndex targetIndex : J) (v : sourceIndex ⟶ targetIndex)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val sourceIndex)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val targetIndex)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (U.property.representative v).restrictedInterpretation A B) :
    familyArrow D U R sourceIndex targetIndex v A B H =
      literalArrow ((D.copyingContextFamily U).obj ⟨R⟩) sourceIndex targetIndex v A B H.toModelHom := rfl

/-- The assembled coefficient object is the same whole native copying theory row. -/
private theorem familySemantics_eq (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    (D.copyingModels U R).toPseudoFunctor' = (D.copyingContextFamily U).obj ⟨R⟩ := rfl

/-- The native coefficient change is the original assembled strong transformation. -/
private theorem nativeFamily_transform_heq (U : D.ClosedContextFamily)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) :
    HEq (coefficientNative D U b) ((D.copyingContextFamily U).map b.toLoc) := HEq.rfl

/-- Changing the row presentation retains the whole original input arrow. -/
private theorem nativeFamily_arrow_heq (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (sourceIndex targetIndex : J) (v : sourceIndex ⟶ targetIndex)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val sourceIndex)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val targetIndex)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (U.property.representative v).restrictedInterpretation A B) :
    HEq (literalArrow (D.copyingModels U R).toPseudoFunctor' sourceIndex targetIndex v A B H.toModelHom)
      (familyArrow D U R sourceIndex targetIndex v A B H) := HEq.rfl

/-- Equal whole rows, transformations and input arrows give equal whole mapped arrows. -/
private theorem mappedArrow_semantics_heq
    {F F' G G' : TheorySemantics.{j,h,u+1,u+1} J} (eF : F = F') (eG : G = G')
    {α : F ⟶ G} {β : F' ⟶ G'} (eα : HEq α β)
    {a : Arrow (TotalCategory F)} {a' : Arrow (TotalCategory F')} (ea : HEq a a') :
    HEq ((Pseudofunctor.CoGrothendieck.map α).mapArrow.obj a)
      ((Pseudofunctor.CoGrothendieck.map β).mapArrow.obj a') := by
  cases eF
  cases eG
  cases eq_of_heq eα
  cases eq_of_heq ea
  rfl

/-- Project a whole-arrow identification only after the native row equality is fixed. -/
private theorem arrow_state_semantics_heq
    {G G' : TheorySemantics.{j,h,u+1,u+1} J} (eG : G = G')
    {a : Arrow (TotalCategory G)} {a' : Arrow (TotalCategory G')} (ea : HEq a a') :
    HEq a.hom.fiber a'.hom.fiber := by
  cases eG
  cases eq_of_heq ea
  rfl

/-- An abstract coefficient family acts by its actual whole-H map and original interchange. -/
private theorem family_map_state {C : Type cb} [Category.{cbh} C]
    (F : CoefficientTheoryFamily.{cb,j,cbh,h,u+1,u+1} C J)
    {R S : C} (b : R ⟶ S) (sourceIndex targetIndex : J) (v : sourceIndex ⟶ targetIndex)
    (A : F.fiber R sourceIndex) (B : F.fiber R targetIndex)
    (f : A ⟶ (F.theoryPullback R v).obj B) :
    HEq ((Pseudofunctor.CoGrothendieck.map (F.map b.toLoc)).mapArrow.obj
      (literalArrow (F.obj ⟨R⟩) sourceIndex targetIndex v A B f)).hom.fiber
      (@CategoryStruct.comp (F.fiber S sourceIndex) (F.fiber S sourceIndex).str.toCategoryStruct _ _ _
        ((F.coefficientChange b sourceIndex).map f) ((F.interchange b v).hom.app B)) :=
  literal_map_state (F.map b.toLoc) sourceIndex targetIndex v A B f

/-- Keep the native whole model arrow opaque when reading a coefficient state.
This has no primitive-record projection or simplifier-generated transport proof. -/
private theorem family_native_arrow_state (U : D.ClosedContextFamily)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    (i l : J) (v : i ⟶ l)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val i)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val l)) R.unop)
    (f : A ⟶ (CopyingTheory.pullback (U.property.representative v).restrictedInterpretation R.unop).obj B) :
    HEq ((Pseudofunctor.CoGrothendieck.map ((D.copyingContextFamily U).map b.toLoc)).mapArrow.obj
      (literalArrow ((D.copyingContextFamily U).obj ⟨R⟩) i l v A B f)).hom.fiber
      (@CategoryStruct.comp ((D.copyingModels U S).toPseudoFunctor'.obj (.mk (op i)))
        ((D.copyingModels U S).toPseudoFunctor'.obj (.mk (op i))).str.toCategoryStruct _ _ _
        (((D.copyingContextFamily U).coefficientChange b i).map f)
        (((D.copyingContextFamily U).interchange b v).hom.app B)) :=
  family_map_state (D.copyingContextFamily U) b i l v A B f

/-- Fix the whole native arrow type before the primitive-map implementation
is passed into the abstract coefficient-state readout. -/
private def typedOriginalHom (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (i l : J) (v : i ⟶ l)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val i)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val l)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (U.property.representative v).restrictedInterpretation A B) :
    A ⟶ (CopyingTheory.pullback (U.property.representative v).restrictedInterpretation R.unop).obj B :=
  H.toModelHom

/-- The typed whole-H alias is exactly the original primitive model arrow. -/
private theorem typedOriginalHom_eq (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (i l : J) (v : i ⟶ l)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val i)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val l)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (U.property.representative v).restrictedInterpretation A B) :
    typedOriginalHom D U R i l v A B H = H.toModelHom := rfl

/-- Apply the accepted native state formula after fixing the whole original Hom type. -/
private theorem family_typed_original_state (U : D.ClosedContextFamily)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    (i l : J) (v : i ⟶ l)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val i)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val l)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (U.property.representative v).restrictedInterpretation A B) :
    HEq ((Pseudofunctor.CoGrothendieck.map ((D.copyingContextFamily U).map b.toLoc)).mapArrow.obj
      (literalArrow ((D.copyingContextFamily U).obj ⟨R⟩) i l v A B
        (typedOriginalHom D U R i l v A B H))).hom.fiber
      (@CategoryStruct.comp ((D.copyingModels U S).toPseudoFunctor'.obj (.mk (op i)))
        ((D.copyingModels U S).toPseudoFunctor'.obj (.mk (op i))).str.toCategoryStruct _ _ _
        (((D.copyingContextFamily U).coefficientChange b i).map
          (typedOriginalHom D U R i l v A B H))
        (((D.copyingContextFamily U).interchange b v).hom.app B)) :=
  family_native_arrow_state D U b i l v A B (typedOriginalHom D U R i l v A B H)

/-- Normalize the original whole H before applying its typed coefficient readout. -/
private theorem family_original_state (U : D.ClosedContextFamily)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    (i l : J) (v : i ⟶ l)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val i)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (U.val l)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (U.property.representative v).restrictedInterpretation A B) :
    HEq ((Pseudofunctor.CoGrothendieck.map ((D.copyingContextFamily U).map b.toLoc)).mapArrow.obj
      (familyArrow D U R i l v A B H)).hom.fiber
      (@CategoryStruct.comp ((D.copyingModels U S).toPseudoFunctor'.obj (.mk (op i)))
        ((D.copyingModels U S).toPseudoFunctor'.obj (.mk (op i))).str.toCategoryStruct _ _ _
        (((D.copyingContextFamily U).coefficientChange b i).map H.toModelHom)
        (((D.copyingContextFamily U).interchange b v).hom.app B)) := by
  rw [familyArrow_eq, ← typedOriginalHom_eq D U R i l v A B H]
  exact family_typed_original_state D U b i l v A B H

/-- Whole native input normalization retains both dependent endpoints and the same original H. -/
private theorem toArrow_literal (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (X : RawChange D U R) :
    toArrow D U R X = literalArrow (D.copyingModels U R).toPseudoFunctor'
      X.source X.target X.theoryArrow X.change.source X.change.target X.change.comparison.toModelHom := rfl

/-- The whole native state projection is the original primitive model arrow. -/
private theorem toArrow_state (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (X : RawChange D U R) :
    (toArrow D U R X).hom.fiber = X.change.comparison.toModelHom := rfl

/-- The original whole native state map changes by Bb(H) followed by the actual χ. -/
theorem coefficientRaw_state (U : D.ClosedContextFamily) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    (X : RawChange D U R) :
    HEq (toArrow D U S (coefficientRaw D U b X)).hom.fiber
      (@CategoryStruct.comp ((D.copyingModels U S).toPseudoFunctor'.obj (.mk (op X.source)))
        ((D.copyingModels U S).toPseudoFunctor'.obj (.mk (op X.source))).str.toCategoryStruct _ _ _
        (((D.copyingContextFamily U).coefficientChange b X.source).map (toArrow D U R X).hom.fiber)
        (((D.copyingContextFamily U).interchange b X.theoryArrow).hom.app X.change.target)) := by
  rw [toArrow_state D U R X]
  have recovered := arrow_state_heq (coefficientRaw_arrow D U b X)
  have nativeWhole := arrow_state_heq (whole_mapped_arrow_eq
    (coefficientTotal D U b) (Pseudofunctor.CoGrothendieck.map (coefficientNative D U b))
    (coefficientTotal_whole_eq D U b) (toArrow_literal D U R X))
  have wholeFamily := mappedArrow_semantics_heq
    (familySemantics_eq D U R) (familySemantics_eq D U S)
    (nativeFamily_transform_heq D U b)
    (nativeFamily_arrow_heq D U R X.source X.target X.theoryArrow
      X.change.source X.change.target X.change.comparison)
  have familyState := arrow_state_semantics_heq (familySemantics_eq D U S) wholeFamily
  have actual := family_original_state D U b X.source X.target X.theoryArrow
    X.change.source X.change.target X.change.comparison
  have finished := recovered.trans (nativeWhole.trans (familyState.trans actual))
  exact finished

/-- The actual coefficient unit retains the existing native modification on total objects and maps. -/
def coefficientUnit (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    coefficientTotal D U (𝟙 R) ≅ 𝟭 (TotalCategory (D.copyingModels U R).toPseudoFunctor') :=
  TotalModificationTransport.mapModificationIso ((D.copyingContextFamily U).mapId ⟨R⟩) ≪≫
    Pseudofunctor.CoGrothendieck.mapIdIso _

/-- The actual coefficient compositor retains every original native theory-unit/composition cell. -/
def coefficientComposition (U : D.ClosedContextFamily) {R S T : Scheme.{u}ᵒᵖ}
    (b : R ⟶ S) (c : S ⟶ T) :
    coefficientTotal D U b ⋙ coefficientTotal D U c ≅ coefficientTotal D U (b ≫ c) :=
  (Pseudofunctor.CoGrothendieck.mapCompIso
    ((D.copyingContextFamily U).map b.toLoc) ((D.copyingContextFamily U).map c.toLoc)).symm ≪≫
    TotalModificationTransport.mapModificationIso (((D.copyingContextFamily U).mapComp b.toLoc c.toLoc).symm)

/-- The completed native proper-context functor transports all original copying raw data. -/
def contextRaw {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
    (X : RawChange D V R) : RawChange D U R :=
  ofArrow D U R ((D.copyingContextModelRestriction inside R).mapArrow.obj (toArrow D V R X))

/-- Context readback recovers the whole actual arrow, including its unchanged original theory index. -/
theorem contextRaw_arrow {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
    (X : RawChange D V R) :
    toArrow D U R (contextRaw D inside R X) =
      (D.copyingContextModelRestriction inside R).mapArrow.obj (toArrow D V R X) := toArrow_ofArrow D U R _

/-- Read the mapped whole arrow before substituting a native model family. -/
private theorem mappedArrow_state {F G : TheorySemantics.{j,h,u+1,u+1} J}
    (L : TotalCategory F ⥤ TotalCategory G) (a : Arrow (TotalCategory F)) :
    HEq (L.mapArrow.obj a).hom.fiber (L.map a.hom).fiber := HEq.rfl

/-- Apply the completed context state theorem with the original model arrow opaque. -/
private theorem context_native_arrow_state {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
    (i l : J) (v : i ⟶ l)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (V.val i)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (V.val l)) R.unop)
    (f : A ⟶ (CopyingTheory.pullback (V.property.representative v).restrictedInterpretation R.unop).obj B) :
    HEq ((D.copyingContextModelRestriction inside R).mapArrow.obj
      (literalArrow (D.copyingModels V R).toPseudoFunctor' i l v A B f)).hom.fiber
      (@CategoryStruct.comp ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op i)))
        ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op i))).str.toCategoryStruct _ _ _
        (((D.copyingContextChange inside R).app (.mk (op i))).toFunctor.map f)
        ((Cat.Hom.toNatIso ((D.copyingContextChange inside R).naturality v.op.toLoc)).hom.app B)) := by
  have mapped := mappedArrow_state (D.copyingContextModelRestriction inside R)
    (literalArrow (D.copyingModels V R).toPseudoFunctor' i l v A B f)
  have actual := D.copyingContextModelRestriction_state inside R
    (literalArrow (D.copyingModels V R).toPseudoFunctor' i l v A B f).hom
  have finished := mapped.trans actual
  exact finished

/-- Apply native context transport after fixing the entire original model Hom type. -/
private theorem context_typed_original_state {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
    (i l : J) (v : i ⟶ l)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (V.val i)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (V.val l)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (V.property.representative v).restrictedInterpretation A B) :
    HEq ((D.copyingContextModelRestriction inside R).mapArrow.obj
      (literalArrow (D.copyingModels V R).toPseudoFunctor' i l v A B
        (typedOriginalHom D V R i l v A B H))).hom.fiber
      (@CategoryStruct.comp ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op i)))
        ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op i))).str.toCategoryStruct _ _ _
        (((D.copyingContextChange inside R).app (.mk (op i))).toFunctor.map
          (typedOriginalHom D V R i l v A B H))
        ((Cat.Hom.toNatIso ((D.copyingContextChange inside R).naturality v.op.toLoc)).hom.app B)) :=
  context_native_arrow_state D inside R i l v A B (typedOriginalHom D V R i l v A B H)

/-- Normalize the original whole H before applying its typed context readout and native χ. -/
private theorem context_original_state {U V : D.ClosedContextFamily}
    (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
    (i l : J) (v : i ⟶ l)
    (A : CopyingTheory.Models (DeclarationContext.Selected.theory (V.val i)) R.unop)
    (B : CopyingTheory.Models (DeclarationContext.Selected.theory (V.val l)) R.unop)
    (H : CopyingTheory.PrimitiveModelMap (V.property.representative v).restrictedInterpretation A B) :
    HEq ((D.copyingContextModelRestriction inside R).mapArrow.obj
      (literalArrow (D.copyingModels V R).toPseudoFunctor' i l v A B H.toModelHom)).hom.fiber
      (@CategoryStruct.comp ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op i)))
        ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op i))).str.toCategoryStruct _ _ _
        (((D.copyingContextChange inside R).app (.mk (op i))).toFunctor.map H.toModelHom)
        ((Cat.Hom.toNatIso ((D.copyingContextChange inside R).naturality v.op.toLoc)).hom.app B)) := by
  rw [← typedOriginalHom_eq D V R i l v A B H]
  exact context_typed_original_state D inside R i l v A B H

/-- Whole native declaration transport retains the exact original context/theory interchange. -/
theorem contextRaw_state {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
    (X : RawChange D V R) :
    HEq (toArrow D U R (contextRaw D inside R X)).hom.fiber
      (@CategoryStruct.comp ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op X.source)))
        ((D.copyingModels U R).toPseudoFunctor'.obj (.mk (op X.source))).str.toCategoryStruct _ _ _
        (((D.copyingContextChange inside R).app (.mk (op X.source))).toFunctor.map (toArrow D V R X).hom.fiber)
        ((Cat.Hom.toNatIso ((D.copyingContextChange inside R).naturality X.theoryArrow.op.toLoc)).hom.app
          X.change.target)) := by
  rw [toArrow_state D V R X]
  have recovered := arrow_state_heq (contextRaw_arrow D inside R X)
  have nativeWhole := arrow_state_heq (whole_mapped_arrow_eq
    (D.copyingContextModelRestriction inside R) (D.copyingContextModelRestriction inside R)
    rfl (toArrow_literal D V R X))
  have actual := context_original_state D inside R X.source X.target X.theoryArrow
    X.change.source X.change.target X.change.comparison
  have finished := recovered.trans (nativeWhole.trans actual)
  exact finished

/-- Every original independent comparison is transported by the native coefficient functor. -/
def coefficientComparison (U : D.ClosedContextFamily) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    {X Y : RawChange D U R}
    (c : TotalComparison (D.copyingModels U R).toPseudoFunctor'
      (toArrow D U R X).hom (toArrow D U R Y).hom) :
    TotalComparison (D.copyingModels U S).toPseudoFunctor'
      (toArrow D U S (coefficientRaw D U b X)).hom
      (toArrow D U S (coefficientRaw D U b Y)).hom :=
  transportComparison (coefficientTotal D U b)
    (coefficientRaw_arrow D U b X) (coefficientRaw_arrow D U b Y) c

/-- The full α,β,state-isomorphism square is exactly the mapped original comparison.
Its κ and χ are those of the completed native coefficient functor. -/
theorem coefficientComparison_actual (U : D.ClosedContextFamily) {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S)
    {X Y : RawChange D U R}
    (c : TotalComparison (D.copyingModels U R).toPseudoFunctor'
      (toArrow D U R X).hom (toArrow D U R Y).hom) :
    (coefficientComparison D U b c).toArrowIso =
      transportedArrowIso (coefficientTotal D U b)
        (coefficientRaw_arrow D U b X) (coefficientRaw_arrow D U b Y) c :=
  transportComparison_actual (coefficientTotal D U b)
    (coefficientRaw_arrow D U b X) (coefficientRaw_arrow D U b Y) c

/-- All original comparisons also pass through every native proper-context restriction. -/
def contextComparison {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
    {X Y : RawChange D V R}
    (c : TotalComparison (D.copyingModels V R).toPseudoFunctor'
      (toArrow D V R X).hom (toArrow D V R Y).hom) :
    TotalComparison (D.copyingModels U R).toPseudoFunctor'
      (toArrow D U R (contextRaw D inside R X)).hom
      (toArrow D U R (contextRaw D inside R Y)).hom :=
  transportComparison (D.copyingContextModelRestriction inside R)
    (contextRaw_arrow D inside R X) (contextRaw_arrow D inside R Y) c

/-- The whole context comparison retains both original inverse endpoint maps and its native χ. -/
theorem contextComparison_actual {U V : D.ClosedContextFamily} (inside : U ≤ V) (R : Scheme.{u}ᵒᵖ)
    {X Y : RawChange D V R}
    (c : TotalComparison (D.copyingModels V R).toPseudoFunctor'
      (toArrow D V R X).hom (toArrow D V R Y).hom) :
    (contextComparison D inside R c).toArrowIso =
      transportedArrowIso (D.copyingContextModelRestriction inside R)
        (contextRaw_arrow D inside R X) (contextRaw_arrow D inside R Y) c :=
  transportComparison_actual (D.copyingContextModelRestriction inside R)
    (contextRaw_arrow D inside R X) (contextRaw_arrow D inside R Y) c

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
