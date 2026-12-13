import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawPathEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientNerveReadback

/-! # Evaluate the actual supported coefficient image of an original raw path -/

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

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "Actual" =>
  FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
local notation "Target" =>
  ObjectProperty.FullSubcategory (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R raw (coefficientImage R b raw))
local notation "action" =>
  originalSupportedCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b

/-- Forget the original support and transported reduct after path evaluation to compare with native
coefficient change in Theorem 7.7. -/
private abbrev supportedForget :=
  (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R raw (coefficientImage R b raw)).ι ⋙
      FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        S (coefficientImage R b raw)

/-- First transport the original raw path into the supported coefficient
fiber, then evaluate its complete image in the native ambient nerve. -/
def supportedRawPathReadback (n : ℕ) :
    FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⥤
      (originalAmbientNerveFamily A U n).obj ⟨S⟩ :=
  (supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ⋙
    changePathsToNerve Target n) ⋙
      changeNerveMap (supportedForget A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b) n

/-- The actual supported raw path transport agrees with the original native
coefficient pseudofunctor after evaluating all edges and their comparisons. -/
def supportedRawPathReadbackIso (n : ℕ) :
    supportedRawPathReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ≅
      originalRawAmbientNerveEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⋙
        ((originalAmbientNerveFamily A U n).map b.toLoc).toFunctor := by
  let source := (FixedRetained.rawPathsEquivalence A U names (@kept) (@trees)
    (@keptRelations) (@keptPartials) R raw n).functor
  let forgetS := changeNerveMap
    (supportedForget A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b) n
  let forgetR := changeNerveMap
    (FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw) n
  let ambient := changeNerveMap (Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) b) n
  exact Functor.isoWhiskerRight (supportedCoefficientPaths_evaluation A U names (@kept) (@trees)
      (@keptRelations) (@keptPartials) R raw b n) forgetS ≪≫
    Functor.associator source (changeNerveMap action n) forgetS ≪≫
    Functor.isoWhiskerLeft source (supportedCoefficientNerve_readback A U names (@kept) (@trees)
      (@keptRelations) (@keptPartials) R raw b n) ≪≫
    (Functor.associator source forgetR ambient).symm ≪≫
    Functor.isoWhiskerLeft (source ⋙ forgetR) (eqToIso (originalAmbientNerveFamily_map A U R n b).symm)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
