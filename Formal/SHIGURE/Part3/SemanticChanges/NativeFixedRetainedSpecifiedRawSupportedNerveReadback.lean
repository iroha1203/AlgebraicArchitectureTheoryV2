import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveCoherence

/-! # Read original supported scalar stages in the coherent supported coefficient family -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges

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

local notation "P" S:max n:max => originalSupportedNerveAt A U names R raw S n
local notation "family" n:max => originalSupportedNerveFamily A U names R raw n
local notation "strictRead" data:max n:max =>
  strictSupportedNerveRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data n

/-- The first actual supported stage agrees with the scalar map of the
same coherent support family. -/
def supportedRawOneStageReadback {S : CommAlgCat.{u} k} (b : R ⟶ S) (n : ℕ) :
    supportedRawOneStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ≅
      supportedRawSourceRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⋙
        ((family n).map b.toLoc).toFunctor :=
  ((P S n).fullyFaithfulι.whiskeringRight _).preimageIso
    (supportedRawPathReadbackIso A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n)

/-- The next actual strict stage is the native scalar map in the same
supported family, with no change in the original datum used for support. -/
def strictSupportedNerveStageReadback {S T : CommAlgCat.{u} k}
    (data : AdmissibleDiagrams S K) (c : S ⟶ T) (n : ℕ) :
    changeNerveMap
        (supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
          R raw data c) n ⋙ strictRead ((admissibleDataChange c).obj data).obj n ≅
      strictRead data.obj n ⋙ ((family n).map c.toLoc).toFunctor :=
  ((P T n).fullyFaithfulι.whiskeringRight _).preimageIso
    (supportedNativeCoefficientNerve_readback A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw data c n ≪≫
      Functor.isoWhiskerLeft
        (strictRead data.obj n ⋙ (P S n).ι) (eqToIso (originalAmbientNerveFamily_map A U S n c).symm))


variable {S T : CommAlgCat.{u} k}

local notation "admitted" data:max =>
  originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data
local notation "evaluate" n:max =>
  supportedRawSourceRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n
local notation "oneRead" f:max n:max =>
  supportedRawOneStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f n
local notation "oneReadback" f:max n:max =>
  supportedRawOneStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f n
local notation "twoRead" b:max c:max n:max =>
  supportedRawTwoStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n
local notation "stage" data:max f:max =>
  supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data f
/-- The supported scalar map as a functor of native nerves, retaining the
original support predicate at both endpoints. -/
abbrev originalSupportedNerveScalarMap {B C : CommAlgCat.{u} k} (f : B ⟶ C) (n : ℕ) :=
  ((family n).map f.toLoc).toFunctor

local notation "scalar" f:max n:max => originalSupportedNerveScalarMap A U names R raw f n
local notation "image" b:max => Functor.obj (admissibleDataChange b) (complete R raw)

/-- Evaluate a transported raw path in the nerve of its supported image to compare the first
coefficient stage in Theorem 7.7. -/
private abbrev witnessedNerve (b : R ⟶ S) (n : ℕ) :
    FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⥤
      ChangeNerveGroupoid (admitted (image b).obj).FullSubcategory n :=
  supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ⋙
    changePathsToNerve (admitted (image b).obj).FullSubcategory n

/-- Reading the actual second supported stage leaves the already read first
image, followed by native scalar extension with the original support. -/
def supportedRawSecondStageReadback (b : R ⟶ S) (c : S ⟶ T) (n : ℕ) :
    twoRead b c n ≅ oneRead b n ⋙ scalar c n := by
  let first := witnessedNerve A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n
  let subsequent := strictSupportedNerveStageReadback A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) R raw (image b) c n
  exact Functor.isoWhiskerLeft first subsequent ≪≫
    (Functor.associator first (strictRead (image b).obj n) (scalar c n)).symm

local notation "secondReadback" b:max c:max n:max =>
  supportedRawSecondStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n

/-- Read the ambient action on a supported comparison to compute the underlying map in the
coefficient square of Theorem 7.7. -/
private theorem scalar_map_hom {B C : CommAlgCat.{u} k} (f : B ⟶ C) (n : ℕ)
    {X Y : (P B n).FullSubcategory} (g : X ⟶ Y) :
    ((scalar f n).map g).hom =
      ((originalAmbientNerveFamily A U n).map f.toLoc).toFunctor.map g.hom :=
  rfl

/-- For two coefficient arrows, read the inverse supported compositor on the underlying chain to
compare both routes in Theorem 7.7. -/
private theorem scalar_compositor_inv_hom (b : R ⟶ S) (c : S ⟶ T) (n : ℕ)
    (X : (P R n).FullSubcategory) :
    (((Cat.Hom.toNatIso ((family n).mapComp b.toLoc c.toLoc)).inv.app X).hom) =
      (Cat.Hom.toNatIso ((originalAmbientNerveFamily A U n).mapComp b.toLoc c.toLoc)).inv.app X.obj :=
  rfl

/-- Apply the support inclusion and the forgetful functor vertexwise to compare chains over a given
fixed datum in Theorem 7.7. -/
private abbrev ambientRead {S : CommAlgCat.{u} k}
    (data : TensorDomainStructure.Diagrams S K) (n : ℕ) :=
  changeNerveMap
    ((admitted data).ι ⋙ FixedRetained.forgetTotal A U names (@kept) (@trees)
      (@keptRelations) (@keptPartials) S data) n

/-- For a chain of admitted objects, identify the underlying supported evaluation with direct
ambient evaluation in Theorem 7.7. -/
private theorem strict_read_ambient_obj {S : CommAlgCat.{u} k}
    (data : TensorDomainStructure.Diagrams S K) (n : ℕ)
    (X : ChangeNerveGroupoid (admitted data).FullSubcategory n) :
    (P S n).ι.obj ((strictRead data n).obj X) =
      (ambientRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data n).obj X :=
  rfl

/-- After one coefficient change, read the transported witnesses in the ambient nerve to align the
two-stage comparison of Theorem 7.7. -/
private theorem one_read_ambient_obj (b : R ⟶ S) (n : ℕ)
    (path : FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n) :
    (supportedRawPathReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n).obj path =
      (ambientRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw (image b).obj n).obj
        ((witnessedNerve A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n).obj path) :=
  rfl

/-- Identify the underlying source chain of a supported raw path with its original ambient
evaluation for the comparison of Theorem 7.7. -/
private theorem source_read_ambient_obj (n : ℕ)
    (path : FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n) :
    ((evaluate n).obj path).obj =
      (originalRawAmbientNerveEvaluation A U names (@kept) (@trees) (@keptRelations)
        (@keptPartials) R raw n).obj path :=
  rfl

/-- The exported compositor of the actual supported image factors through
its two stage readbacks and the restricted native coefficient compositor.
This identifies the comparisons on all nerve cells in Theorem 7.7. -/
theorem supportedRawNerveComposition_readback (b : R ⟶ S) (c : S ⟶ T) (n : ℕ) :
    supportedRawNerveComposition A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n =
      secondReadback b c n ≪≫ Functor.isoWhiskerRight (oneReadback b n) (scalar c n) ≪≫
        Functor.associator (evaluate n) (scalar b n) (scalar c n) ≪≫
        Functor.isoWhiskerLeft (evaluate n)
          (Cat.Hom.toNatIso ((family n).mapComp b.toLoc c.toLoc)).symm ≪≫
        (oneReadback (b ≫ c) n).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext path
  apply ObjectProperty.hom_ext
  simp only [supportedRawNerveComposition, twoSupportedRawPathStages_comp, supportedRawPathsComposition,
    supportedRawSecondStageReadback, supportedRawOneStageReadback, strictSupportedNerveStageReadback,
    Iso.trans_hom, Iso.symm_hom, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.preimageIso_inv, Functor.FullyFaithful.whiskeringRight_preimage_app,
    scalar_map_hom, scalar_compositor_inv_hom, ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_obj, Category.id_comp, Category.assoc]
  dsimp only [strict_read_ambient_obj, one_read_ambient_obj, source_read_ambient_obj, Functor.comp_obj]

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
