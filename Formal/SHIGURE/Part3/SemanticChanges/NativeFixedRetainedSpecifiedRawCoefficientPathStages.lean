import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientStageReadback
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientPathCoherence

/-! # Composition of original supported coefficient paths through the actual second stage -/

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

variable {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)

local notation "image" => Functor.obj (admissibleDataChange b) (complete R raw)
local notation "nextImage" => Functor.obj (admissibleDataChange c) image
local notation "support" d:max =>
  originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw d
local notation "paths" n:max =>
  supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n
local notation "stage" =>
  supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw image c
local notation "readPath" n:max f:max =>
  supportedRawPathReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f n

/-- Read the first supported image in the intermediate ambient category to apply the second
coefficient action of Theorem 7.7. -/
private abbrev imageInclusion :=
  (support (image).obj).ι ⋙ FixedRetained.forgetTotal A U names (@kept) (@trees)
    (@keptRelations) (@keptPartials) S (image).obj

/-- Use the original support at the twice changed datum to compare the staged path with direct
extension in Theorem 7.7. -/
private abbrev nextImageInclusion :=
  (support (nextImage).obj).ι ⋙ FixedRetained.forgetTotal A U names (@kept) (@trees)
    (@keptRelations) (@keptPartials) T (nextImage).obj

/-- Follow both actual supported coefficient stages, evaluating the first path
in its supported nerve and keeping the same original support in the second. -/
def twoSupportedRawPathStages (n : ℕ) :
    FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⥤
      (originalAmbientNerveFamily A U n).obj ⟨T⟩ :=
  paths n ⋙ (changePathsToNerve (support (image).obj).FullSubcategory n ⋙
    (changeNerveMap stage n ⋙ changeNerveMap
      (nextImageInclusion A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c) n))

/-- Compatibility of the compositor with both actual supported stages, reading
the sequential and direct paths in the common native coefficient nerve. -/
def twoSupportedRawPathStages_comp (n : ℕ) :
    twoSupportedRawPathStages A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n ≅
      readPath n (b ≫ c) := by
  let e := changePathsToNerve (support (image).obj).FullSubcategory n
  let forget := changeNerveMap
    (imageInclusion A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b) n
  let ambient := changeNerveMap (Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) c) n
  let reindex := supportedNativeCoefficientNerve_readback A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) R raw image c n
  exact Functor.isoWhiskerLeft (paths n ⋙ e) reindex ≪≫
    (Functor.associator (paths n ⋙ e) forget ambient).symm ≪≫
    Functor.isoWhiskerLeft (readPath n b) (eqToIso (originalAmbientNerveFamily_map A U S n c).symm) ≪≫
    supportedRawPathsComposition A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
