import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveReadback

/-! # Relative associativity of three actual originally supported stages -/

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

local notation "P" S:max n:max => originalSupportedNerveAt A U names R raw S n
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

/-- Reconstruct the first supported image from the transported witnesses to test associativity
across three coefficient stages in Theorem 7.7. -/
private abbrev firstWitnessedNerve (n : ℕ) :
    actualPaths n ⥤ ChangeNerveGroupoid (strict (coefficientImage R b raw)).FullSubcategory n :=
  supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ⋙
    changePathsToNerve (strict (coefficientImage R b raw)).FullSubcategory n

local notation "first" n:max =>
  firstWitnessedNerve A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n
local notation "Db" => Functor.obj (admissibleDataChange b) (complete R raw)
local notation "Dbc" => Functor.obj (admissibleDataChange c) Db
local notation "Dbcd" => Functor.obj (admissibleDataChange d) Dbc

/-- All three stages are the actual strict coefficient functors, keeping the
support of the original raw diagram throughout. -/
def supportedRawThreeStageRead (n : ℕ) : actualPaths n ⥤ (P V n).FullSubcategory :=
  ((first n ⋙ changeNerveMap (stage Db c) n) ⋙ changeNerveMap (stage Dbc d) n) ⋙
    readStrict (Dbcd).obj n

local notation "triple" n:max =>
  supportedRawThreeStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c d n

local notation "scalar" f:max n:max => originalSupportedNerveScalarMap A U names R raw f n
local notation "twoRead" b:max c:max n:max =>
  supportedRawTwoStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n
local notation "secondReadback" b:max c:max n:max =>
  supportedRawSecondStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n
local notation "oneReadback" f:max n:max =>
  supportedRawOneStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f n

/-- Read the actual third stage, keeping the first two actual images together
in their supported native target. -/
def supportedRawThirdStageReadback (n : ℕ) :
    triple n ≅ twoRead b c n ⋙ scalar d n := by
  let firstTwo := first n ⋙ changeNerveMap (stage Db c) n
  let readBC := readStrict (Dbc).obj n
  let readBCD := readStrict (Dbcd).obj n
  let third := changeNerveMap (stage Dbc d) n
  let cmp := strictSupportedNerveStageReadback A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) R raw Dbc d n
  exact Functor.associator firstTwo third readBCD ≪≫
    Functor.isoWhiskerLeft firstTwo cmp ≪≫
    (Functor.associator firstTwo readBC (scalar d n)).symm

/-- Normalize three actual strict supported stages using their whole
comparison with the coefficient functors in the common supported nerve. -/
def supportedRawThreeStageReadback (n : ℕ) :
    triple n ≅ evaluate n ⋙
      ((((family n).map b.toLoc) ≫ ((family n).map c.toLoc)) ≫ ((family n).map d.toLoc)).toFunctor :=
  supportedRawThirdStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c d n ≪≫
    Functor.isoWhiskerRight
      (secondReadback b c n ≪≫ Functor.isoWhiskerRight (oneReadback b n) (scalar c n) ≪≫
        Functor.associator (evaluate n) (scalar b n) (scalar c n)) (scalar d n) ≪≫
    Functor.associator (evaluate n) (scalar b n ⋙ scalar c n) (scalar d n)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
