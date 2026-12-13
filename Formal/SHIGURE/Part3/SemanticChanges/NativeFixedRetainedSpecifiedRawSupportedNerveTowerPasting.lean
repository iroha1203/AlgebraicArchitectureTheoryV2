import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveStrictStageComposition
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveTower

/-! # The two pastes of actual originally supported coefficient comparisons -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization SHIGURE.ConstrainedChanges

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

variable {S T V : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) (d : T ⟶ V)

local notation "family" n:max => originalSupportedNerveFamily A U names R raw n
local notation "evaluate" n:max =>
  supportedRawSourceRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n
local notation "actualPaths" n:max =>
  FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n
local notation "readStrict" data:max n:max =>
  strictSupportedNerveRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data n
local notation "stage" data:max f:max =>
  supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data f
local notation "strict" data:max =>
  originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data

/-- For Theorem 7.7, evaluate the first scalar image in the fiber over the transported datum.
Membership in its full subcategory tests support on the original shared data over R. -/
private abbrev initialNerve (n : ℕ) :
    actualPaths n ⥤ ChangeNerveGroupoid (strict (coefficientImage R b raw)).FullSubcategory n :=
  supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ⋙
    changePathsToNerve (strict (coefficientImage R b raw)).FullSubcategory n

local notation "first" n:max =>
  initialNerve A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n
local notation "Db" => Functor.obj (admissibleDataChange b) (complete R raw)
local notation "Dbc" => Functor.obj (admissibleDataChange c) Db
local notation "Dbcd" => Functor.obj (admissibleDataChange d) Dbc

local notation "scalar" f:max n:max => originalSupportedNerveScalarMap A U names R raw f n
local notation "oneRead" f:max n:max =>
  supportedRawOneStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f n
local notation "oneReadback" f:max n:max =>
  supportedRawOneStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f n
local notation "secondReadback" b:max c:max n:max =>
  supportedRawSecondStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n
local notation "thirdReadback" n:max =>
  supportedRawThirdStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c d n
local notation "normalize" n:max =>
  supportedRawThreeStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c d n
local notation "triple" n:max =>
  supportedRawThreeStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c d n
local notation "compare" b:max c:max n:max =>
  supportedRawNerveComposition A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n
local notation "compareTail" data:max c:max d:max n:max =>
  strictSupportedNerveStageComposition A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data c d n
/-- For three composable algebra maps in Theorem 7.7, use the supported nerve action on their
associator to align the direct images in the right paste. -/
private abbrev scalarAssociator (n : ℕ) := (family n).map₂Iso (α_ b.toLoc c.toLoc d.toLoc)

local notation "mapAssoc" n:max => scalarAssociator A U names R raw b c d n

/-- Paste the actual comparisons by composing the first two scalar stages, then
comparing their direct image followed by the third stage to the total image. -/
def supportedRawThreeStageLeft (n : ℕ) : triple n ≅ oneRead ((b ≫ c) ≫ d) n :=
  thirdReadback n ≪≫ Functor.isoWhiskerRight (compare b c n) (scalar d n) ≪≫
    (secondReadback (b ≫ c) d n).symm ≪≫ compare (b ≫ c) d n

/-- Paste the actual comparisons by composing the last two scalar stages over
the actual first image, then comparing with the total image. The final readback
aligns the two direct coefficient images by the scalar associator. -/
def supportedRawThreeStageRight (n : ℕ) : triple n ≅ oneRead ((b ≫ c) ≫ d) n := by
  let C := changeNerveMap (stage Db c) n
  let D := changeNerveMap (stage Dbc d) n
  let readBCD := readStrict (Dbcd).obj n
  exact Functor.associator (first n ⋙ C) D readBCD ≪≫
    Functor.associator (first n) C (D ⋙ readBCD) ≪≫
    Functor.isoWhiskerLeft (first n) (compareTail Db c d n) ≪≫
    compare b (c ≫ d) n ≪≫ oneReadback (b ≫ (c ≫ d)) n ≪≫
    Functor.isoWhiskerLeft (evaluate n) (Cat.Hom.toNatIso (mapAssoc n)).symm ≪≫
    (oneReadback ((b ≫ c) ≫ d) n).symm

local notation "leftPaste" n:max =>
  supportedRawThreeStageLeft A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c d n
local notation "rightPaste" n:max =>
  supportedRawThreeStageRight A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c d n
local notation "direct" n:max => oneReadback ((b ≫ c) ≫ d) n

/-- Cancel a natural isomorphism component against its inverse after applying any functor, as needed
under the third scalar map in Theorem 7.7. -/
private theorem map_inv_hom_app_assoc {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} (e : F ≅ G) (x : C) (H : D ⥤ E) {Y : E} (tail : H.obj (G.obj x) ⟶ Y) :
    H.map (e.inv.app x) ≫ H.map (e.hom.app x) ≫ tail = tail :=
  Iso.map_inv_hom_id_assoc (e.app x) H tail

/-- For three supported scalar stages in Theorem 7.7, cancel intermediate readbacks to expose the
compositors for the left bracketing. -/
private theorem left_paste_readback (n : ℕ) :
    (leftPaste n).hom =
      (normalize n).hom ≫ Functor.whiskerLeft (evaluate n)
        (((family n).mapComp b.toLoc c.toLoc).inv ▷ (family n).map d.toLoc ≫
          ((family n).mapComp (b.toLoc ≫ c.toLoc) d.toLoc).inv).toNatTrans ≫ (direct n).inv := by
  apply NatTrans.ext
  funext path
  simp only [supportedRawThreeStageLeft, supportedRawThreeStageReadback, supportedRawNerveComposition_readback,
    Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso_inv, Cat.Hom.toNatTrans_comp,
    Cat.whiskerRight_toNatTrans, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.comp_obj, Functor.map_comp, Category.assoc,
    Category.id_comp, Category.comp_id, Iso.inv_hom_id_app_assoc]
  rw [map_inv_hom_app_assoc (oneReadback (b ≫ c) n) path (scalar d n)]
  simp only [Quiver.Hom.comp_toLoc, originalSupportedNerveScalarMap]

/-- Use naturality for the last two scalar stages to express the right paste of Theorem 7.7 in the
same coordinates as the left, retaining both associators. -/
private theorem right_paste_readback (n : ℕ) :
    (rightPaste n).hom =
      (normalize n).hom ≫ Functor.whiskerLeft (evaluate n)
        ((α_ ((family n).map b.toLoc) ((family n).map c.toLoc) ((family n).map d.toLoc)).hom ≫
          (family n).map b.toLoc ◁ ((family n).mapComp c.toLoc d.toLoc).inv ≫
          ((family n).mapComp b.toLoc (c.toLoc ≫ d.toLoc)).inv ≫
          (family n).map₂ (α_ b.toLoc c.toLoc d.toLoc).inv).toNatTrans ≫ (direct n).inv := by
  let m := ((family n).mapComp c.toLoc d.toLoc).inv.toNatTrans
  apply NatTrans.ext
  funext path
  simp only [supportedRawThreeStageRight, supportedRawThreeStageReadback, supportedRawNerveComposition_readback,
    strictSupportedNerveStageComposition, supportedRawThirdStageReadback, supportedRawSecondStageReadback,
    Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso_inv, Cat.Hom.toNatTrans_comp,
    Cat.whiskerLeft_toNatTrans, Cat.associator_hom_toNatTrans, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app, Functor.comp_obj,
    Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id, Iso.inv_hom_id_app_assoc]
  simp only [coefficientImage, Iso.inv_hom_id_app_assoc,
    originalSupportedNerveScalarMap, Quiver.Hom.comp_toLoc]
  rw [← m.naturality_assoc]
  simp only [m, scalarAssociator, PrelaxFunctor.map₂Iso_inv, Cat.Hom.comp_toFunctor,
    Functor.comp_map, Functor.comp_obj, Category.id_comp]

/-- The two bracketings of the three actual supported coefficient stages from
an original raw path agree as isomorphisms of the whole supported native
nerve in Theorem 7.7, including all edges and comparisons. -/
theorem supportedRawThreeStage_relativeAssociativity (n : ℕ) : leftPaste n = rightPaste n := by
  apply Iso.ext
  rw [left_paste_readback, right_paste_readback]
  exact congrArg (fun η => (normalize n).hom ≫ η ≫ (direct n).inv)
    (supportedRawNerveAssociativity A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw b c d n)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
