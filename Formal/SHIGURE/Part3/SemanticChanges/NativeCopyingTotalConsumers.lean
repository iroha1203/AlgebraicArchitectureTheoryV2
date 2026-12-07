import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveComparisonEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedPrimitiveMaps
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.TotalModificationTransport

/-! # All original copying sheaf maps in total coefficient and context semantics

Independent native models retain their own local splitting data. Raw H is an
arbitrary family of sheaf arrows satisfying the original translated graphs and
predicates. The dependent sum retains the original permitted theory arrow.
No common rank, common splitting cover or invertibility of H is imposed.
Whole inverse laws and actual coefficient/context χ readouts connect those
original data to the existing total category and its complete comparisons.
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

/-- Original indices and the existing independent native primitive-change record. -/
structure RawChange (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) where
  /-- The independently supplied original source index. -/
  source : J
  /-- The independently supplied original target index. -/
  target : J
  /-- The entire original quotient theory arrow between the two indices. -/
  theoryArrow : source ⟶ target
  /-- The existing independent locally split endpoint models and every primitive-preserving sheaf map. -/
  change : CopyingTheory.PrimitiveChange (B₀ := R.unop)
    (U.property.representative theoryArrow).restrictedInterpretation

/-- Primitive translated equations generate the actual original total arrow. -/
def toArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (X : RawChange D U R) :
    Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor') :=
  Arrow.mk (show (⟨X.source, X.change.source⟩ : TotalCategory (D.copyingModels U R).toPseudoFunctor') ⟶
    ⟨X.target, X.change.target⟩ from ⟨X.theoryArrow, X.change.comparison.toModelHom⟩)

/-- Every actual total arrow supplies the whole original independent sheaf models and H. -/
def ofArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (a : Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor')) : RawChange D U R :=
  ⟨a.left.base, a.right.base, a.hom.base,
    ⟨a.left.fiber, a.right.fiber, CopyingTheory.PrimitiveModelMap.ofModelHom a.hom.fiber⟩⟩

/-- The original native total arrow is recovered as a whole, not up to a selected preimage. -/
theorem toArrow_ofArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    (a : Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor')) :
    toArrow D U R (ofArrow D U R a) = a := by
  rcases a with ⟨⟨i, A⟩, ⟨l, B⟩, ⟨v, f⟩⟩
  change Arrow.mk (T := TotalCategory (D.copyingModels U R).toPseudoFunctor')
    (show (⟨i, A⟩ : TotalCategory (D.copyingModels U R).toPseudoFunctor') ⟶ ⟨l, B⟩ from
      ⟨v, (CopyingTheory.PrimitiveModelMap.ofModelHom f).toModelHom⟩) = _
  rw [CopyingTheory.PrimitiveModelMap.toModelHom_ofModelHom]
  rfl

/-- The entire original dependent sum survives, including both independent local model choices. -/
theorem ofArrow_toArrow (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (X : RawChange D U R) :
    ofArrow D U R (toArrow D U R X) = X := by
  rcases X with ⟨i, l, v, A, B, H⟩
  change (⟨i, l, v, ⟨A, B, CopyingTheory.PrimitiveModelMap.ofModelHom H.toModelHom⟩⟩ : RawChange D U R) = _
  rw [CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom]

/-- The original raw data present every actual total arrow, without a new mixed category. -/
def arrowEquiv (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    RawChange D U R ≃ Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor') where
  toFun := toArrow D U R
  invFun := ofArrow D U R
  left_inv := ofArrow_toArrow D U R
  right_inv := toArrow_ofArrow D U R

/-- The whole carrier sheaf arrow, and hence every section at every test object, is unchanged. -/
theorem toArrow_carrier (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (X : RawChange D U R)
    (s : (DeclarationContext.Selected.theory (U.val X.source)).signature.SortType) :
    (toArrow D U R X).hom.fiber.hom.onSort s = X.change.comparison.val s := rfl

/-- All α,β and native state isomorphisms use the existing complete κ-square comparison API. -/
def comparisonEquiv (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) (X Y : RawChange D U R) :
    TotalComparison (D.copyingModels U R).toPseudoFunctor' (toArrow D U R X).hom (toArrow D U R Y).hom ≃
      (change (TotalCategory (D.copyingModels U R).toPseudoFunctor') (toArrow D U R X).hom ⟶
        change (TotalCategory (D.copyingModels U R).toPseudoFunctor') (toArrow D U R Y).hom) :=
  totalComparisonChangeHomEquiv _ _ _

/-- Recover every independent α, β and native state comparison from an actual whole comparison. -/
def recoverComparison (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    {a b : Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor')}
    (g : (Core.mk a : ChangeGroupoid (TotalCategory (D.copyingModels U R).toPseudoFunctor')) ⟶ Core.mk b) :
    TotalComparison (D.copyingModels U R).toPseudoFunctor'
      (toArrow D U R (ofArrow D U R a)).hom (toArrow D U R (ofArrow D U R b)).hom :=
  (comparisonEquiv D U R (ofArrow D U R a) (ofArrow D U R b)).symm
    ((eqToIso (congrArg Core.mk (toArrow_ofArrow D U R a))).hom ≫ g ≫
      (eqToIso (congrArg Core.mk (toArrow_ofArrow D U R b))).inv)

/-- Reading and reconstructing restores the entire comparison, including both inverse endpoints. -/
theorem recoverComparison_actual (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ)
    {a b : Arrow (TotalCategory (D.copyingModels U R).toPseudoFunctor')}
    (g : (Core.mk a : ChangeGroupoid (TotalCategory (D.copyingModels U R).toPseudoFunctor')) ⟶ Core.mk b) :
    (eqToIso (congrArg Core.mk (toArrow_ofArrow D U R a))).inv ≫
        comparisonEquiv D U R (ofArrow D U R a) (ofArrow D U R b) (recoverComparison D U R g) ≫
      (eqToIso (congrArg Core.mk (toArrow_ofArrow D U R b))).hom = g := by
  unfold recoverComparison
  rw [Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The whole mapped Arrow isomorphism, typed while both total categories are abstract. -/
private def transportedArrowIso {F G : TheorySemantics.{j,h,u+1,u+1} J}
    (L : TotalCategory F ⥤ TotalCategory G)
    {a a' : Arrow (TotalCategory F)} {b b' : Arrow (TotalCategory G)}
    (ea : b = L.mapArrow.obj a) (eb : b' = L.mapArrow.obj a')
    (c : TotalComparison F a.hom a'.hom) : b ≅ b' :=
  eqToIso ea ≪≫ L.mapArrow.mapIso c.toArrowIso ≪≫ (eqToIso eb).symm

/-- Whole readout of the mapped comparison keeps both inverse endpoint transports. -/
private theorem transportedArrowIso_whole {F G : TheorySemantics.{j,h,u+1,u+1} J}
    (L : TotalCategory F ⥤ TotalCategory G)
    {a a' : Arrow (TotalCategory F)} {b b' : Arrow (TotalCategory G)}
    (ea : b = L.mapArrow.obj a) (eb : b' = L.mapArrow.obj a')
    (c : TotalComparison F a.hom a'.hom) :
    transportedArrowIso L ea eb c =
      eqToIso ea ≪≫ L.mapArrow.mapIso c.toArrowIso ≪≫ (eqToIso eb).symm := rfl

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

open CategoryTheory.Bicategory

/-- Transport four whole native functor equalities before specializing the copying models. -/
private theorem nativeFunctorSquareTransport
    {C₀ C₁ C₂ C₃ : Type (u+1)}
    [Category.{u+1} C₀] [Category.{u+1} C₁] [Category.{u+1} C₂] [Category.{u+1} C₃]
    {F₁ F₁' : C₀ ⥤ C₁} {F₂ F₂' : C₁ ⥤ C₃}
    {G₁ G₁' : C₀ ⥤ C₂} {G₂ G₂' : C₂ ⥤ C₃}
    (left₁ : F₁ = F₁') (left₂ : F₂ = F₂')
    (right₁ : G₁ = G₁') (right₂ : G₂ = G₂')
    (square : F₁' ⋙ F₂' = G₁' ⋙ G₂') : F₁ ⋙ F₂ = G₁ ⋙ G₂ :=
  (congrArg (fun F => F ⋙ F₂) left₁).trans
    ((congrArg (fun F => F₁' ⋙ F) left₂).trans
      (square.trans ((congrArg (fun F => F ⋙ G₂) right₁).trans
        (congrArg (fun F => G₁' ⋙ F) right₂)).symm))

/-- Fix the entire native component equality before using it in strong-transformation naturality. -/
private theorem nativeContextCoefficientComponent {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S)
    (i : LocallyDiscrete Jᵒᵖ) :
    (D.copyingContextChange inside R ≫ (D.copyingContextRows U).change f).app i =
      ((D.copyingContextRows V).change f ≫ D.copyingContextChange inside S).app i := by
  apply Cat.ext
  simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
  have contextR : ((D.copyingContextChange inside R).app i).toFunctor =
      Copying.restrictCopyingPresentation (inside i.as.unop) R.unop :=
    D.copyingContextChange_app inside R i.as.unop
  have contextS : ((D.copyingContextChange inside S).app i).toFunctor =
      Copying.restrictCopyingPresentation (inside i.as.unop) S.unop :=
    D.copyingContextChange_app inside S i.as.unop
  have coefficientU : (((D.copyingContextRows U).change f).app i).toFunctor =
      Copying.restrictCopyingCoefficients
        (DeclarationContext.Selected.theory (U.val i.as.unop)) f.unop :=
    D.copyingContextFamily_coefficientChange U f i.as.unop
  have coefficientV : (((D.copyingContextRows V).change f).app i).toFunctor =
      Copying.restrictCopyingCoefficients
        (DeclarationContext.Selected.theory (V.val i.as.unop)) f.unop :=
    D.copyingContextFamily_coefficientChange V f i.as.unop
  have finished := nativeFunctorSquareTransport contextR coefficientU coefficientV contextS
    (SetTheory.copying_context_coefficient_square (inside i.as.unop) f.unop)
  exact finished

/-- Actual sheaf coefficient and declaration reducts generate the original context/scalar modification. -/
private def nativeContextCoefficientModification {U V : D.ClosedContextFamily}
    (inside : U ≤ V) {R S : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (f : R ⟶ S) :
    (D.copyingContextChange inside R ≫ (D.copyingContextRows U).change f) ≅
      ((D.copyingContextRows V).change f ≫ D.copyingContextChange inside S) :=
  Pseudofunctor.StrongTrans.isoMk
    (F := (D.copyingModels V R).toPseudoFunctor')
    (G := (D.copyingModels U S).toPseudoFunctor')
    (η := D.copyingContextChange inside R ≫ (D.copyingContextRows U).change f)
    (θ := (D.copyingContextRows V).change f ≫ D.copyingContextChange inside S)
    (fun i => eqToIso (nativeContextCoefficientComponent D inside f i))
    (by
      intro i m h
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        SetTheory.ChosenInterpretations.copyingContextChange, TheoryRows.change,
        Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])

/-- Lift the generated native cell to the same two actual total functor paths. -/
private def totalContextCoefficientSquare {A B C E : TheorySemantics.{j,h,u+1,u+1} J}
    (α : A ⟶ B) (β : B ⟶ E) (γ : A ⟶ C) (δ : C ⟶ E)
    (square : α ≫ β ≅ γ ≫ δ) :
    Pseudofunctor.CoGrothendieck.map α ⋙ Pseudofunctor.CoGrothendieck.map β ≅
      Pseudofunctor.CoGrothendieck.map γ ⋙ Pseudofunctor.CoGrothendieck.map δ :=
  (Pseudofunctor.CoGrothendieck.mapCompIso α β).symm ≪≫
    TotalModificationTransport.mapModificationIso square ≪≫
      Pseudofunctor.CoGrothendieck.mapCompIso γ δ

/-- Keep the complete arrow comparison typed before any concrete native family is substituted. -/
private def wholeFunctorArrowIso {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) (a : Arrow C) : L.mapArrow.obj a ≅ M.mapArrow.obj a :=
  Arrow.isoOfNatIso e a

/-- The same-H square as one whole proposition in abstract endpoint categories. -/
private def wholeMapStateSquare {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) (a : Arrow C) : Prop :=
  L.map a.hom ≫ e.hom.app a.right = e.hom.app a.left ≫ M.map a.hom

/-- Naturality of the given whole functor isomorphism supplies its complete state square. -/
private theorem wholeMapStateSquare_holds {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) (a : Arrow C) : wholeMapStateSquare e a :=
  e.hom.naturality a.hom

/-- Classify the complete Arrow isomorphism generated by the same functor comparison. -/
private def wholeFunctorComparison {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) :
    TotalComparison G (L.map a.hom) (M.map a.hom) :=
  TotalComparison.ofArrowIso (wholeFunctorArrowIso e a)

/-- Reconstructing the independent comparison data returns the same complete Arrow isomorphism. -/
private theorem wholeFunctorComparison_actual {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) :
    (wholeFunctorComparison e a).toArrowIso = wholeFunctorArrowIso e a :=
  TotalComparison.toArrowIso_ofArrowIso _

/-- Name the complete equality before specializing a large native semantic family. -/
private def wholeFunctorComparisonRecovery {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) : Prop :=
    (wholeFunctorComparison e a).toArrowIso = wholeFunctorArrowIso e a

/-- The named recovery proposition is the same full comparison inverse equality. -/
private theorem wholeFunctorComparisonRecovery_holds {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {L M : TotalCategory F ⥤ TotalCategory G} (e : L ≅ M) (a : Arrow (TotalCategory F)) :
    wholeFunctorComparisonRecovery e a := wholeFunctorComparison_actual e a

/-- Whole naturality at an arbitrary original arrow comparison. -/
private def wholeComparisonSquare {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) {a a' : Arrow C} (g : a ⟶ a') : Prop :=
  L.mapArrow.map g ≫ (wholeFunctorArrowIso e a').hom =
    (wholeFunctorArrowIso e a).hom ≫ M.mapArrow.map g

/-- The whole functor isomorphism is natural on every original Arrow comparison. -/
private theorem wholeComparisonSquare_holds {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) {a a' : Arrow C} (g : a ⟶ a') : wholeComparisonSquare e g :=
  ((Functor.mapArrowFunctor C E).mapIso e).hom.naturality g

/-- The original coefficient/context square acts on the whole native total category.
The modification is generated from the completed SEM-C native functor square. -/
def coefficientContextIso {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) :
    D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b ≅
      coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S :=
  totalContextCoefficientSquare (D.copyingContextChange inside R)
    ((D.copyingContextRows U).change b) ((D.copyingContextRows V).change b)
    (D.copyingContextChange inside S) (nativeContextCoefficientModification D inside b)

/-- The two native paths commute on the same original whole H, including their χ components. -/
theorem coefficientContext_H {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :
    wholeMapStateSquare (coefficientContextIso D inside b) (toArrow D V R X) :=
  wholeMapStateSquare_holds (coefficientContextIso D inside b) (toArrow D V R X)

/-- Both original endpoints and their whole H define the actual comparison between the two paths. -/
def coefficientContextArrowIso {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :=
  wholeFunctorArrowIso
    (C := TotalCategory (D.copyingModels V R).toPseudoFunctor')
    (E := TotalCategory (D.copyingModels U S).toPseudoFunctor')
    (L := D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b)
    (M := coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S)
    (coefficientContextIso D inside b) (toArrow D V R X)

/-- Recover the independent α,β,state isomorphisms and κ-square of that actual path comparison. -/
def coefficientContextComparison {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :
    TotalComparison (D.copyingModels U S).toPseudoFunctor'
      ((D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b).map (toArrow D V R X).hom)
      ((coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S).map (toArrow D V R X).hom) :=
  wholeFunctorComparison
    (F := (D.copyingModels V R).toPseudoFunctor')
    (G := (D.copyingModels U S).toPseudoFunctor')
    (L := D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b)
    (M := coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S)
    (coefficientContextIso D inside b) (toArrow D V R X)

/-- Classification reconstructs the complete same-H comparison, including both inverses. -/
theorem coefficientContextComparison_actual {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (X : RawChange D V R) :
    wholeFunctorComparisonRecovery
      (F := (D.copyingModels V R).toPseudoFunctor')
      (G := (D.copyingModels U S).toPseudoFunctor')
      (L := D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b)
      (M := coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S)
      (coefficientContextIso D inside b) (toArrow D V R X) :=
  wholeFunctorComparisonRecovery_holds
    (F := (D.copyingModels V R).toPseudoFunctor')
    (G := (D.copyingModels U S).toPseudoFunctor')
    (L := D.copyingContextModelRestriction inside R ⋙ coefficientTotal D U b)
    (M := coefficientTotal D V b ⋙ D.copyingContextModelRestriction inside S)
    (coefficientContextIso D inside b) (toArrow D V R X)

/-- The same total χ is natural in every original independent comparison, with no invertibility condition on H. -/
theorem coefficientContext_allComparisons {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) {X Y : RawChange D V R}
    (c : TotalComparison (D.copyingModels V R).toPseudoFunctor'
      (toArrow D V R X).hom (toArrow D V R Y).hom) :
    wholeComparisonSquare (coefficientContextIso D inside b) c.toArrowIso.hom :=
  wholeComparisonSquare_holds (coefficientContextIso D inside b) c.toArrowIso.hom

/-- Component readout used only to prove the two joint coherence equations below. -/
private def isoHomTransport {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} (e : L ≅ M) : Prop :=
  ∀ X, ∃ p : L.obj X = M.obj X, e.hom.app X = eqToHom p

/-- Composition of these same equality-transport components retains their whole endpoint equality. -/
private theorem isoHomTransport_trans {C E : Type*} [Category* C] [Category* E]
    {L M N : C ⥤ E} {e : L ≅ M} {f : M ≅ N}
    (he : isoHomTransport e) (hf : isoHomTransport f) : isoHomTransport (e ≪≫ f) := by
  intro X
  obtain ⟨p, hp⟩ := he X
  obtain ⟨q, hq⟩ := hf X
  exact ⟨p.trans q, by simp only [Iso.trans_hom, NatTrans.comp_app, hp, hq, eqToHom_trans]⟩

/-- A native modification whose components are the original whole-functor equalities
retains exactly those equality transports on the actual total objects. -/
private theorem totalModification_transport {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {α β : F ⟶ G} (e : α ≅ β)
    (native : ∀ i, ∃ p : (α.app ⟨op i⟩).toFunctor = (β.app ⟨op i⟩).toFunctor,
      TotalModificationTransport.nativeIso e i = eqToIso p) :
    isoHomTransport (TotalModificationTransport.mapModificationIso e) := by
  intro X
  obtain ⟨p, hp⟩ := native X.base
  refine ⟨congrArg (fun L : F.obj ⟨op X.base⟩ ⥤ G.obj ⟨op X.base⟩ =>
    (⟨X.base, L.obj X.fiber⟩ : TotalCategory G)) p, ?_⟩
  change (Pseudofunctor.CoGrothendieck.ι G X.base).map
    ((TotalModificationTransport.nativeIso e X.base).hom.app X.fiber) = eqToHom _
  rw [hp]
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map]

/-- The actual total compositor keeps its original equality-transport component. -/
private theorem totalMapComp_transport {F G H : TheorySemantics.{j,h,u+1,u+1} J}
    (α : F ⟶ G) (β : G ⟶ H) :
    isoHomTransport (Pseudofunctor.CoGrothendieck.mapCompIso α β) := by
  intro X
  exact ⟨rfl, by simp only [Pseudofunctor.CoGrothendieck.mapCompIso,
    NatIso.ofComponents_hom_app, eqToIso.hom]⟩

/-- The inverse total compositor keeps the reverse equality transport. -/
private theorem totalMapComp_inv_transport {F G H : TheorySemantics.{j,h,u+1,u+1} J}
    (α : F ⟶ G) (β : G ⟶ H) :
    isoHomTransport (Pseudofunctor.CoGrothendieck.mapCompIso α β).symm := by
  intro X
  exact ⟨rfl, by simp only [Pseudofunctor.CoGrothendieck.mapCompIso,
    Iso.symm_hom, NatIso.ofComponents_inv_app, eqToIso.inv]⟩

/-- The actual total identity comparison retains its whole object equality. -/
private theorem totalMapId_transport (F : TheorySemantics.{j,h,u+1,u+1} J) :
    isoHomTransport (Pseudofunctor.CoGrothendieck.mapIdIso F) := by
  intro X
  exact ⟨rfl, by simp only [Pseudofunctor.CoGrothendieck.mapIdIso,
    NatIso.ofComponents_hom_app, eqToIso.hom]⟩

/-- Project an opaque whole native component equality only after both transformations are abstract. -/
private theorem nativeIso_transport_fromComponent {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {α β : F ⟶ G} (e : α ≅ β) (i : J) (p : α.app ⟨op i⟩ = β.app ⟨op i⟩)
    (whole : CoefficientTheoryFamily.modificationAt e i = eqToIso p) :
    TotalModificationTransport.nativeIso e i = eqToIso (congrArg Cat.Hom.toFunctor p) :=
  (congrArg Cat.Hom.toNatIso whole).trans (TheoryRows.natIso_transport p)

/-- Ordinary native coefficient functors generate the same whole unit cell before projection. -/
private theorem strictNativeUnit {B : Type cb} [Category.{cbh} B]
    (F : B ⥤ Cat.{u+1,u+1}) (R : B) :
    F.toPseudoFunctor'.mapId ⟨R⟩ = eqToIso (F.map_id R) := rfl

/-- Ordinary native coefficient functors generate the same whole inverse compositor before projection. -/
private theorem strictNativeComposition {B : Type cb} [Category.{cbh} B]
    (F : B ⥤ Cat.{u+1,u+1}) {R S T : B} (b : R ⟶ S) (c : S ⟶ T) :
    (F.toPseudoFunctor'.mapComp b.toLoc c.toLoc).symm = eqToIso (F.map_comp b c).symm := rfl

/-- Read a modification generated by whole component equalities before substituting any native row. -/
private theorem isoMk_native_transport {F G : TheorySemantics.{j,h,u+1,u+1} J}
    {α β : F ⟶ G} (components : ∀ a, α.app a = β.app a)
    (natural : ∀ {a b} (f : a ⟶ b),
      F.map f ◁ (eqToIso (components b)).hom ≫ (β.naturality f).hom =
        (α.naturality f).hom ≫ (eqToIso (components a)).hom ▷ G.map f) :
    ∀ i, ∃ p, TotalModificationTransport.nativeIso
      (Pseudofunctor.StrongTrans.isoMk (fun a => eqToIso (components a)) natural) i = eqToIso p := by
  intro i
  refine ⟨congrArg Cat.Hom.toFunctor (components ⟨op i⟩), ?_⟩
  exact nativeIso_transport_fromComponent _ i (components ⟨op i⟩) rfl

/-- Keep the original strict unit witness behind an existential whole-cell readout. -/
private theorem strictNativeUnit_transport {B : Type cb} [Category.{cbh} B]
    (F : B ⥤ Cat.{u+1,u+1}) (R : B) :
    ∃ p, F.toPseudoFunctor'.mapId ⟨R⟩ = eqToIso p :=
  ⟨F.map_id R, strictNativeUnit F R⟩

/-- Keep the original strict compositor witness behind an existential whole-cell readout. -/
private theorem strictNativeComposition_transport {B : Type cb} [Category.{cbh} B]
    (F : B ⥤ Cat.{u+1,u+1}) {R S T : B} (b : R ⟶ S) (c : S ⟶ T) :
    ∃ p, (F.toPseudoFunctor'.mapComp b.toLoc c.toLoc).symm = eqToIso p :=
  ⟨(F.map_comp b c).symm, strictNativeComposition F b c⟩

/-- The assembled whole unit retains each abstract native coefficient-unit component. -/
private theorem assembledUnit_transport {B : Type cb} [Category.{cbh} B]
    (A : TheoryRows.{cb,cbh,j,h,u+1,u+1} B Jᵒᵖ)
    (hu : ∀ R, A.UnitNatural R)
    (hc : ∀ {R S T} (b : R ⟶ S) (c : S ⟶ T), A.CompNatural b c)
    (R : B) (native : ∀ i, ∃ p, (A.coeff (op i)).mapId ⟨R⟩ = eqToIso p) :
    ∀ i, ∃ p, TotalModificationTransport.nativeIso ((A.assemble hu hc).mapId ⟨R⟩) i = eqToIso p := by
  intro i
  obtain ⟨p, hp⟩ := native i
  refine ⟨congrArg Cat.Hom.toFunctor p, ?_⟩
  apply nativeIso_transport_fromComponent _ i p
  change (A.coeff (op i)).mapId ⟨R⟩ = eqToIso p
  exact hp

/-- The assembled whole compositor retains each abstract inverse native coefficient component. -/
private theorem assembledComposition_transport {B : Type cb} [Category.{cbh} B]
    (A : TheoryRows.{cb,cbh,j,h,u+1,u+1} B Jᵒᵖ)
    (hu : ∀ R, A.UnitNatural R)
    (hc : ∀ {R S T} (b : R ⟶ S) (c : S ⟶ T), A.CompNatural b c)
    {R S T : B} (b : R ⟶ S) (c : S ⟶ T)
    (native : ∀ i, ∃ p, ((A.coeff (op i)).mapComp b.toLoc c.toLoc).symm = eqToIso p) :
    ∀ i, ∃ p, TotalModificationTransport.nativeIso ((A.assemble hu hc).mapComp b.toLoc c.toLoc).symm i = eqToIso p := by
  intro i
  obtain ⟨p, hp⟩ := native i
  refine ⟨congrArg Cat.Hom.toFunctor p, ?_⟩
  apply nativeIso_transport_fromComponent _ i p
  change ((A.coeff (op i)).mapComp b.toLoc c.toLoc).symm = eqToIso p
  exact hp

/-- These readouts use the same native cells, not newly selected comparison isomorphisms. -/
private theorem coefficientContext_transport {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S : Scheme.{u}ᵒᵖ} (b : R ⟶ S) : isoHomTransport (coefficientContextIso D inside b) := by
  have native := isoMk_native_transport
    (F := (D.copyingModels V R).toPseudoFunctor')
    (G := (D.copyingModels U S).toPseudoFunctor')
    (α := D.copyingContextChange inside R ≫ (D.copyingContextRows U).change b)
    (β := (D.copyingContextRows V).change b ≫ D.copyingContextChange inside S)
    (nativeContextCoefficientComponent D inside b)
    (fun {i m} h => (nativeContextCoefficientModification D inside b).hom.as.naturality h)
  exact isoHomTransport_trans
    (e := (Pseudofunctor.CoGrothendieck.mapCompIso
      (D.copyingContextChange inside R) ((D.copyingContextRows U).change b)).symm)
    (f := TotalModificationTransport.mapModificationIso (nativeContextCoefficientModification D inside b) ≪≫
      Pseudofunctor.CoGrothendieck.mapCompIso ((D.copyingContextRows V).change b) (D.copyingContextChange inside S))
    (totalMapComp_inv_transport (D.copyingContextChange inside R) ((D.copyingContextRows U).change b))
    (isoHomTransport_trans
      (e := TotalModificationTransport.mapModificationIso (nativeContextCoefficientModification D inside b))
      (f := Pseudofunctor.CoGrothendieck.mapCompIso ((D.copyingContextRows V).change b) (D.copyingContextChange inside S))
      (totalModification_transport (nativeContextCoefficientModification D inside b) native)
      (totalMapComp_transport ((D.copyingContextRows V).change b) (D.copyingContextChange inside S)))

/-- Read the actual assembled native unit through the same total unit comparison. -/
private theorem coefficientUnit_transport (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    isoHomTransport (coefficientUnit D U R) := by
  have native := assembledUnit_transport (D.copyingContextRows U)
    (CopyingTheory.copyingRows.reindex_unitNatural
      (D.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingUnitNatural)
    (CopyingTheory.copyingRows.reindex_compNatural
      (D.restrictedTheoryFunctor U.val U.property).op @CopyingTheory.copyingCompNatural)
    R (fun i => strictNativeUnit_transport
      (Copying.copyingCoefficients (DeclarationContext.Selected.theory (U.val i))) R)
  exact isoHomTransport_trans
    (totalModification_transport ((D.copyingContextFamily U).mapId ⟨R⟩) native)
    (totalMapId_transport (D.copyingModels U R).toPseudoFunctor')

/-- Read the actual assembled native compositor through the same total composition comparison. -/
private theorem coefficientComposition_transport (U : D.ClosedContextFamily)
    {R S T : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (c : S ⟶ T) :
    isoHomTransport (coefficientComposition D U b c) := by
  have native := assembledComposition_transport (D.copyingContextRows U)
    (CopyingTheory.copyingRows.reindex_unitNatural
      (D.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingUnitNatural)
    (CopyingTheory.copyingRows.reindex_compNatural
      (D.restrictedTheoryFunctor U.val U.property).op @CopyingTheory.copyingCompNatural)
    b c (fun i => strictNativeComposition_transport
      (Copying.copyingCoefficients (DeclarationContext.Selected.theory (U.val i))) b c)
  exact isoHomTransport_trans
    (totalMapComp_inv_transport ((D.copyingContextFamily U).map b.toLoc) ((D.copyingContextFamily U).map c.toLoc))
    (totalModification_transport ((D.copyingContextFamily U).mapComp b.toLoc c.toLoc).symm native)

/-- The complete unit equation, stated while both endpoint categories are abstract. -/
private def wholeUnitSquare {C E : Type*} [Category* C] [Category* E]
    (K : C ⥤ E) {L : C ⥤ C} {M : E ⥤ E}
    (chi : K ⋙ M ≅ L ⋙ K) (unitC : L ≅ 𝟭 C) (unitE : M ≅ 𝟭 E) (X : C) : Prop :=
  chi.hom.app X ≫ K.map (unitC.hom.app X) = unitE.hom.app (K.obj X)

/-- Equality-transport components satisfy the complete joint unit equation without additional coherence input. -/
private theorem wholeUnitSquare_holds {C E : Type*} [Category* C] [Category* E]
    (K : C ⥤ E) {L : C ⥤ C} {M : E ⥤ E}
    (chi : K ⋙ M ≅ L ⋙ K) (unitC : L ≅ 𝟭 C) (unitE : M ≅ 𝟭 E)
    (hc : isoHomTransport chi) (huC : isoHomTransport unitC) (huE : isoHomTransport unitE) (X : C) :
    wholeUnitSquare K chi unitC unitE X := by
  obtain ⟨p, hp⟩ := hc X
  obtain ⟨q, hq⟩ := huC X
  obtain ⟨r, hr⟩ := huE (K.obj X)
  dsimp only [wholeUnitSquare]
  rw [hp, hq, hr, eqToHom_map, eqToHom_trans]

/-- The full joint tower equation, before substituting any copying realization. -/
private def wholeTowerSquare
    {R₀ R₁ S₀ S₁ T₀ T₁ : Type*}
    [Category* R₀] [Category* R₁] [Category* S₀] [Category* S₁] [Category* T₀] [Category* T₁]
    (K : R₀ ⥤ R₁) (L : S₀ ⥤ S₁) (M : T₀ ⥤ T₁)
    (B₀ : R₀ ⥤ S₀) (B₁ : R₁ ⥤ S₁) (C₀ : S₀ ⥤ T₀) (C₁ : S₁ ⥤ T₁)
    {D₀ : R₀ ⥤ T₀} {D₁ : R₁ ⥤ T₁}
    (chiB : K ⋙ B₁ ≅ B₀ ⋙ L) (chiC : L ⋙ C₁ ≅ C₀ ⋙ M) (chiBC : K ⋙ D₁ ≅ D₀ ⋙ M)
    (mu₀ : B₀ ⋙ C₀ ≅ D₀) (mu₁ : B₁ ⋙ C₁ ≅ D₁) (X : R₀) : Prop :=
  C₁.map (chiB.hom.app X) ≫ chiC.hom.app (B₀.obj X) ≫ M.map (mu₀.hom.app X) =
    mu₁.hom.app (K.obj X) ≫ chiBC.hom.app X

/-- Functoriality of equality transport gives the complete joint tower equation for the same five cells. -/
private theorem wholeTowerSquare_holds
    {R₀ R₁ S₀ S₁ T₀ T₁ : Type*}
    [Category* R₀] [Category* R₁] [Category* S₀] [Category* S₁] [Category* T₀] [Category* T₁]
    (K : R₀ ⥤ R₁) (L : S₀ ⥤ S₁) (M : T₀ ⥤ T₁)
    (B₀ : R₀ ⥤ S₀) (B₁ : R₁ ⥤ S₁) (C₀ : S₀ ⥤ T₀) (C₁ : S₁ ⥤ T₁)
    {D₀ : R₀ ⥤ T₀} {D₁ : R₁ ⥤ T₁}
    (chiB : K ⋙ B₁ ≅ B₀ ⋙ L) (chiC : L ⋙ C₁ ≅ C₀ ⋙ M) (chiBC : K ⋙ D₁ ≅ D₀ ⋙ M)
    (mu₀ : B₀ ⋙ C₀ ≅ D₀) (mu₁ : B₁ ⋙ C₁ ≅ D₁)
    (hb : isoHomTransport chiB) (hc : isoHomTransport chiC) (hbc : isoHomTransport chiBC)
    (hm₀ : isoHomTransport mu₀) (hm₁ : isoHomTransport mu₁) (X : R₀) :
    wholeTowerSquare K L M B₀ B₁ C₀ C₁ chiB chiC chiBC mu₀ mu₁ X := by
  obtain ⟨p, hp⟩ := hb X
  obtain ⟨q, hq⟩ := hc (B₀.obj X)
  obtain ⟨r, hr⟩ := hbc X
  obtain ⟨s, hs⟩ := hm₀ X
  obtain ⟨t, ht⟩ := hm₁ (K.obj X)
  dsimp only [wholeTowerSquare]
  rw [hp, hq, hr, hs, ht]
  simp only [eqToHom_map, eqToHom_trans]

/-- The same total joint χ commutes with the actual native coefficient unit on every whole model. -/
theorem coefficientContext_unit {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) (X : TotalCategory (D.copyingModels V R).toPseudoFunctor') :
    wholeUnitSquare (D.copyingContextModelRestriction inside R)
      (coefficientContextIso D inside (𝟙 R)) (coefficientUnit D V R) (coefficientUnit D U R) X :=
  wholeUnitSquare_holds (D.copyingContextModelRestriction inside R)
    (coefficientContextIso D inside (𝟙 R)) (coefficientUnit D V R) (coefficientUnit D U R)
    (coefficientContext_transport D inside (𝟙 R)) (coefficientUnit_transport D V R)
    (coefficientUnit_transport D U R) X

/-- The same total joint χ commutes with the actual native coefficient compositor on every whole model. -/
theorem coefficientContext_tower {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S T : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (c : S ⟶ T)
    (X : TotalCategory (D.copyingModels V R).toPseudoFunctor') :
    wholeTowerSquare (D.copyingContextModelRestriction inside R)
      (D.copyingContextModelRestriction inside S) (D.copyingContextModelRestriction inside T)
      (coefficientTotal D V b) (coefficientTotal D U b) (coefficientTotal D V c) (coefficientTotal D U c)
      (coefficientContextIso D inside b) (coefficientContextIso D inside c) (coefficientContextIso D inside (b ≫ c))
      (coefficientComposition D V b c) (coefficientComposition D U b c) X :=
  wholeTowerSquare_holds (D.copyingContextModelRestriction inside R)
    (D.copyingContextModelRestriction inside S) (D.copyingContextModelRestriction inside T)
    (coefficientTotal D V b) (coefficientTotal D U b) (coefficientTotal D V c) (coefficientTotal D U c)
    (coefficientContextIso D inside b) (coefficientContextIso D inside c) (coefficientContextIso D inside (b ≫ c))
    (coefficientComposition D V b c) (coefficientComposition D U b c)
    (coefficientContext_transport D inside b) (coefficientContext_transport D inside c)
    (coefficientContext_transport D inside (b ≫ c)) (coefficientComposition_transport D V b c)
    (coefficientComposition_transport D U b c) X

/-- The complete unit path through the same joint χ and source coefficient unit. -/
private def jointUnitLeft {C E : Type*} [Category* C] [Category* E]
    (K : C ⥤ E) {L : C ⥤ C} {M : E ⥤ E}
    (chi : K ⋙ M ≅ L ⋙ K) (unitC : L ≅ 𝟭 C) : K ⋙ M ≅ K :=
  chi ≪≫ Functor.isoWhiskerRight unitC K ≪≫ Functor.leftUnitor K

/-- The complete unit path through the same target coefficient unit. -/
private def jointUnitRight {C E : Type*} [Category* C] [Category* E]
    (K : C ⥤ E) {M : E ⥤ E} (unitE : M ≅ 𝟭 E) : K ⋙ M ≅ K :=
  Functor.isoWhiskerLeft K unitE ≪≫ Functor.rightUnitor K

/-- The unit components determine equality of both whole natural isomorphisms and their inverses. -/
private theorem jointUnit_whole {C E : Type*} [Category* C] [Category* E]
    (K : C ⥤ E) {L : C ⥤ C} {M : E ⥤ E}
    (chi : K ⋙ M ≅ L ⋙ K) (unitC : L ≅ 𝟭 C) (unitE : M ≅ 𝟭 E)
    (h : ∀ X, wholeUnitSquare K chi unitC unitE X) :
    jointUnitLeft K chi unitC = jointUnitRight K unitE := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simpa only [jointUnitLeft, jointUnitRight, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app, Category.assoc,
    wholeUnitSquare] using congrArg
      (fun f : M.obj (K.obj X) ⟶ K.obj X => f ≫ 𝟙 (K.obj X)) (h X)

/-- The full tower path through the two original joint cells and the source compositor. -/
private def jointTowerLeft
    {R₀ R₁ S₀ S₁ T₀ T₁ : Type*}
    [Category* R₀] [Category* R₁] [Category* S₀] [Category* S₁] [Category* T₀] [Category* T₁]
    (K : R₀ ⥤ R₁) (L : S₀ ⥤ S₁) (M : T₀ ⥤ T₁)
    (B₀ : R₀ ⥤ S₀) (B₁ : R₁ ⥤ S₁) (C₀ : S₀ ⥤ T₀) (C₁ : S₁ ⥤ T₁)
    {D₀ : R₀ ⥤ T₀}
    (chiB : K ⋙ B₁ ≅ B₀ ⋙ L) (chiC : L ⋙ C₁ ≅ C₀ ⋙ M)
    (mu₀ : B₀ ⋙ C₀ ≅ D₀) : K ⋙ (B₁ ⋙ C₁) ≅ D₀ ⋙ M :=
  (Functor.associator K B₁ C₁).symm ≪≫
    Functor.isoWhiskerRight chiB C₁ ≪≫ Functor.associator B₀ L C₁ ≪≫
    Functor.isoWhiskerLeft B₀ chiC ≪≫ (Functor.associator B₀ C₀ M).symm ≪≫
    Functor.isoWhiskerRight mu₀ M

/-- The full tower path through the same target compositor and the joint composite cell. -/
private def jointTowerRight
    {R₀ R₁ S₁ T₀ T₁ : Type*}
    [Category* R₀] [Category* R₁] [Category* S₁] [Category* T₀] [Category* T₁]
    (K : R₀ ⥤ R₁) (M : T₀ ⥤ T₁) (B₁ : R₁ ⥤ S₁) (C₁ : S₁ ⥤ T₁)
    {D₀ : R₀ ⥤ T₀} {D₁ : R₁ ⥤ T₁}
    (chiBC : K ⋙ D₁ ≅ D₀ ⋙ M) (mu₁ : B₁ ⋙ C₁ ≅ D₁) : K ⋙ (B₁ ⋙ C₁) ≅ D₀ ⋙ M :=
  Functor.isoWhiskerLeft K mu₁ ≪≫ chiBC

/-- The tower components determine equality of the whole natural isomorphisms, with all associators retained. -/
private theorem jointTower_whole
    {R₀ R₁ S₀ S₁ T₀ T₁ : Type*}
    [Category* R₀] [Category* R₁] [Category* S₀] [Category* S₁] [Category* T₀] [Category* T₁]
    (K : R₀ ⥤ R₁) (L : S₀ ⥤ S₁) (M : T₀ ⥤ T₁)
    (B₀ : R₀ ⥤ S₀) (B₁ : R₁ ⥤ S₁) (C₀ : S₀ ⥤ T₀) (C₁ : S₁ ⥤ T₁)
    {D₀ : R₀ ⥤ T₀} {D₁ : R₁ ⥤ T₁}
    (chiB : K ⋙ B₁ ≅ B₀ ⋙ L) (chiC : L ⋙ C₁ ≅ C₀ ⋙ M) (chiBC : K ⋙ D₁ ≅ D₀ ⋙ M)
    (mu₀ : B₀ ⋙ C₀ ≅ D₀) (mu₁ : B₁ ⋙ C₁ ≅ D₁)
    (h : ∀ X, wholeTowerSquare K L M B₀ B₁ C₀ C₁ chiB chiC chiBC mu₀ mu₁ X) :
    jointTowerLeft K L M B₀ B₁ C₀ C₁ chiB chiC mu₀ = jointTowerRight K M B₁ C₁ chiBC mu₁ := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simpa only [jointTowerLeft, jointTowerRight, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc, wholeTowerSquare] using h X

/-- Whole functor-isomorphism equality acts on every original arrow and every arrow comparison. -/
private theorem allArrowIso_congr {C E : Type*} [Category* C] [Category* E]
    {L M : C ⥤ E} {e f : L ≅ M} (h : e = f) :
    (Functor.mapArrowFunctor C E).mapIso e = (Functor.mapArrowFunctor C E).mapIso f :=
  congrArg (fun q : L ≅ M => (Functor.mapArrowFunctor C E).mapIso q) h

/-- The actual joint unit law is a whole natural-isomorphism equality on all original H and all comparisons. -/
theorem coefficientContext_unit_whole {U V : D.ClosedContextFamily} (inside : U ≤ V)
    (R : Scheme.{u}ᵒᵖ) :
    (Functor.mapArrowFunctor (TotalCategory (D.copyingModels V R).toPseudoFunctor')
      (TotalCategory (D.copyingModels U R).toPseudoFunctor')).mapIso
      (jointUnitLeft (D.copyingContextModelRestriction inside R)
        (coefficientContextIso D inside (𝟙 R)) (coefficientUnit D V R)) =
    (Functor.mapArrowFunctor (TotalCategory (D.copyingModels V R).toPseudoFunctor')
      (TotalCategory (D.copyingModels U R).toPseudoFunctor')).mapIso
      (jointUnitRight (D.copyingContextModelRestriction inside R) (coefficientUnit D U R)) :=
  allArrowIso_congr (jointUnit_whole (D.copyingContextModelRestriction inside R)
    (coefficientContextIso D inside (𝟙 R)) (coefficientUnit D V R) (coefficientUnit D U R)
    (coefficientContext_unit D inside R))

/-- The actual joint tower law is a whole natural-isomorphism equality on all original H and all comparisons. -/
theorem coefficientContext_tower_whole {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R S T : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (c : S ⟶ T) :
    (Functor.mapArrowFunctor (TotalCategory (D.copyingModels V R).toPseudoFunctor')
      (TotalCategory (D.copyingModels U T).toPseudoFunctor')).mapIso
      (jointTowerLeft (D.copyingContextModelRestriction inside R)
        (D.copyingContextModelRestriction inside S) (D.copyingContextModelRestriction inside T)
        (coefficientTotal D V b) (coefficientTotal D U b) (coefficientTotal D V c) (coefficientTotal D U c)
        (coefficientContextIso D inside b) (coefficientContextIso D inside c) (coefficientComposition D V b c)) =
    (Functor.mapArrowFunctor (TotalCategory (D.copyingModels V R).toPseudoFunctor')
      (TotalCategory (D.copyingModels U T).toPseudoFunctor')).mapIso
      (jointTowerRight (D.copyingContextModelRestriction inside R) (D.copyingContextModelRestriction inside T)
        (coefficientTotal D U b) (coefficientTotal D U c)
        (coefficientContextIso D inside (b ≫ c)) (coefficientComposition D U b c)) :=
  allArrowIso_congr (jointTower_whole (D.copyingContextModelRestriction inside R)
        (D.copyingContextModelRestriction inside S) (D.copyingContextModelRestriction inside T)
        (coefficientTotal D V b) (coefficientTotal D U b) (coefficientTotal D V c) (coefficientTotal D U c)
    (coefficientContextIso D inside b) (coefficientContextIso D inside c) (coefficientContextIso D inside (b ≫ c))
    (coefficientComposition D V b c) (coefficientComposition D U b c)
    (coefficientContext_tower D inside b c))

section OriginalInterpretation
variable {S T : Theory.{u}} {X : Scheme.{u}} (i : Interpretation S T)
  {A : CopyingTheory.Models S X} {B : CopyingTheory.Models T X}

/-- Any original interpretation and arbitrary native raw H generate their actual all-theory total arrow. -/
def originalArrow (H : CopyingTheory.PrimitiveModelMap i A B) :
    Arrow (TotalCategory (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor') :=
  Arrow.mk (show (⟨S, A⟩ : TotalCategory (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor') ⟶
    ⟨T, B⟩ from ⟨Theory.ofInterpretation i, H.toModelHom⟩)

/-- The all-theory total state is the entire original carrier sheaf map, with every section retained. -/
theorem originalArrow_carrier (H : CopyingTheory.PrimitiveModelMap i A B) (s : S.signature.SortType) :
    (originalArrow i H).hom.fiber.hom.onSort s = H.val s := rfl

/-- Independent native fixed data are consumed through the completed whole fixed-Hom correspondence. -/
theorem fixed_raw_to_total {K : Signature.{u}} (names : Subsignature K S.signature)
    (data : SheafStructure K (Scheme.zariskiTopology.over X))
    (A' : CopyingTheory.FixedCopyingModel names data)
    (fixedB : Copying.restrictDeclarations names.val ((CopyingTheory.pullback i X).obj B).obj = data)
    (H : CopyingTheory.FixedPrimitiveModelMap i names data A' B fixedB) (s : S.signature.SortType) :
    (originalArrow i (CopyingTheory.PrimitiveModelMap.ofModelHom
      (CopyingTheory.FixedCopyingModel.Hom.modelHom
        (CopyingTheory.fixedPrimitiveHomEquiv i names data A' B fixedB H)))).hom.fiber.hom.onSort s =
      H.val.val s := rfl

/-- Consume the entire completed specified-endpoint fiber, including its supplied identifications. -/
def endpointFiberRaw (C : CopyingTheory.PrimitiveEndpointFiber i A B) :
    CopyingTheory.PrimitiveModelMap i A B :=
  CopyingTheory.PrimitiveModelMap.ofModelHom
    ((CopyingTheory.primitiveEndpointFiberEquivalence i A B).functor.obj C).as

/-- The strict endpoint completion produces an actual original all-theory total arrow. -/
def endpointFiberTotal (C : CopyingTheory.PrimitiveEndpointFiber i A B) :
    Arrow (TotalCategory (CopyingTheory.copyingRows.row (op X)).toPseudoFunctor') :=
  originalArrow i (endpointFiberRaw i C)

/-- Strict completion followed by readback restores the whole original primitive H. -/
theorem endpointFiberRaw_all_raw (H : CopyingTheory.PrimitiveModelMap i A B) :
    endpointFiberRaw i (CopyingTheory.primitiveStrictObject i A B H.toModelHom) = H := by
  change CopyingTheory.PrimitiveModelMap.ofModelHom
    (CopyingTheory.strictPrimitiveHom (CopyingTheory.primitiveStrictObject i A B H.toModelHom)) = H
  rw [CopyingTheory.strictPrimitiveHom_strictObject,
    CopyingTheory.PrimitiveModelMap.ofModelHom_toModelHom]

/-- Every original whole native Hom is represented, with no rank or invertibility condition. -/
theorem endpointFiberTotal_all_hom (f : A ⟶ (CopyingTheory.pullback i X).obj B) :
    endpointFiberTotal i (CopyingTheory.primitiveStrictObject i A B f) =
      originalArrow i (CopyingTheory.PrimitiveModelMap.ofModelHom f) := by
  change originalArrow i (CopyingTheory.PrimitiveModelMap.ofModelHom
    (CopyingTheory.strictPrimitiveHom (CopyingTheory.primitiveStrictObject i A B f))) = _
  rw [CopyingTheory.strictPrimitiveHom_strictObject]

/-- The actual total state is the completed whole native model Hom. -/
theorem endpointFiberTotal_whole (C : CopyingTheory.PrimitiveEndpointFiber i A B) :
    (endpointFiberTotal i C).hom.fiber = CopyingTheory.strictPrimitiveHom C :=
  CopyingTheory.PrimitiveModelMap.toModelHom_ofModelHom _

/-- All sections of all native carrier sheaves retain both supplied endpoint identifications. -/
theorem endpointFiberTotal_apply (C : CopyingTheory.PrimitiveEndpointFiber i A B)
    (s : S.signature.SortType) (V : (Over X)ᵒᵖ) (x : (A.obj.carrier s).val.obj V) :
    ((endpointFiberTotal i C).hom.fiber.hom.onSort s).val.app V x =
      ((CopyingTheory.primitiveTargetIdentification C).hom.hom.onSort (i.onSort s)).val.app V
        ((C.fst.comparison.val s).val.app V
          (((CopyingTheory.primitiveSourceIdentification C).inv.hom.onSort s).val.app V x)) := by
  rw [endpointFiberTotal_whole]
  exact CopyingTheory.strictPrimitiveHom_apply C s V x

/-- Fixed reduct completion preserves the whole original H, in addition to its shared identities. -/
theorem fixed_raw_whole {K : Signature.{u}} (names : Subsignature K S.signature)
    (data : SheafStructure K (Scheme.zariskiTopology.over X))
    (A' : CopyingTheory.FixedCopyingModel names data)
    (fixedB : Copying.restrictDeclarations names.val ((CopyingTheory.pullback i X).obj B).obj = data)
    (H : CopyingTheory.FixedPrimitiveModelMap i names data A' B fixedB) :
    CopyingTheory.PrimitiveModelMap.ofModelHom
      (CopyingTheory.FixedCopyingModel.Hom.modelHom
        (CopyingTheory.fixedPrimitiveHomEquiv i names data A' B fixedB H)) = H.val :=
  congrArg Subtype.val (CopyingTheory.fixedPrimitiveHomEquiv_raw_roundtrip i names data A' B fixedB H)

end OriginalInterpretation

section Examples
open CopyingPrimitiveExamples

/-- The actual all-theory total consumer accepts the original noninjective sheaf H. -/
theorem positive_total_noninjective :
    (originalArrow (Interpretation.identity PrimitiveComparisonExamples.theory) positive).hom.fiber.hom.onSort true = 𝟙 _ ∧
      ¬ Function.Injective (((originalArrow (Interpretation.identity PrimitiveComparisonExamples.theory) positive).hom.fiber.hom.onSort false).val.app
        (op (Over.mk (𝟙 base)))) := by
  change positive.val true = 𝟙 _ ∧ ¬ Function.Injective ((positive.val false).val.app (op (Over.mk (𝟙 base))))
  exact ⟨positive_fixes_value, positive_state_not_injective⟩

/-- A wrong original identity H cannot enter the actual total consumer through primitive admission. -/
theorem negative_identity_no_raw :
    ¬ ∃ H : CopyingTheory.PrimitiveModelMap (Interpretation.identity PrimitiveComparisonExamples.theory)
      (endpoint false true) (endpoint false false),
      H.val = (fun _ => Copying.constantCarrierMap base (id : Bool → Bool)) := by
  rintro ⟨H, same⟩
  apply identity_domain_fails
  simpa only [same] using H.property

end Examples
end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
