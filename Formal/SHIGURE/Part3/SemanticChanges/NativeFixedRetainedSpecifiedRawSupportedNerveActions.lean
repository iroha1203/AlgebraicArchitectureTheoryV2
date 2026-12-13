import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveFamily
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientPaths
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientSupportStages

/-! # The common original support target of actual coefficient paths -/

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
local notation "strict" data:max =>
  originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data
local notation "sourceRead" n:max =>
  originalRawAmbientNerveEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n

/-- Include the originally supported fixed objects and forget the prescribed datum to read their
chains in the common nerve of Theorem 7.7. -/
private abbrev strictRead {S : CommAlgCat.{u} k} (data : TensorDomainStructure.Diagrams S K) :=
  (strict data).ι ⋙ FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) S data

/-- The full nerve of actual strictly fixed coefficient images lands in the
same original supported native nerve, including all comparisons. -/
def strictSupportedNerveRead {S : CommAlgCat.{u} k} (data : TensorDomainStructure.Diagrams S K) (n : ℕ) :
    ChangeNerveGroupoid (strict data).FullSubcategory n ⥤ (P S n).FullSubcategory :=
  (P S n).lift
    (changeNerveMap (strictRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data) n)
    (fun X i => (X.of.obj i).property)

/-- Evaluating the original path retains its support at every original vertex. -/
def supportedRawSourceRead (n : ℕ) :
    FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⥤
      (P R n).FullSubcategory :=
  (P R n).lift (sourceRead n) (fun X i =>
    let Y := ((FixedRetained.rawPathsEquivalence A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw n).functor.obj X).of.obj i
    FixedRetained.RawLocal.local_admission A U names R raw Y.base Y.fiber)

/-- Read the actual supported scalar image of the original path in the common
original support target. -/
def supportedRawOneStageRead {S : CommAlgCat.{u} k} (b : R ⟶ S) (n : ℕ) :
    FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⥤
      (P S n).FullSubcategory :=
  (supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ⋙
    changePathsToNerve (strict (coefficientImage R b raw)).FullSubcategory n) ⋙
      strictSupportedNerveRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        R raw (coefficientImage R b raw) n

/-- Read two actual supported scalar stages. The support of stage two still
uses the original ring and raw datum at every vertex. -/
def supportedRawTwoStageRead {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) (n : ℕ) :
    FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⥤
      (P T n).FullSubcategory :=
  let image := (admissibleDataChange b).obj (complete R raw)
  let second := supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) R raw image c
  supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ⋙
    (changePathsToNerve (strict (coefficientImage R b raw)).FullSubcategory n ⋙
      (changeNerveMap second n ⋙ strictSupportedNerveRead A U names (@kept) (@trees) (@keptRelations)
        (@keptPartials) R raw ((admissibleDataChange c).obj image).obj n))

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
