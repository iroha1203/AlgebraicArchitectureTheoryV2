import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientPaths
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Simplex and Segal comparisons for the supported coefficient action -/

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

/-- Use the path equivalence at the original supported context to compare Segal decompositions under
coefficient change in Theorem 7.7. -/
private abbrev sourcePathEvaluation (n : ℕ) :=
  FixedRetained.rawPathsEquivalence A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n

/-- The original supported coefficient functor commutes with every simplex
operation, including adjacent composition and insertion of an identity. -/
theorem supportedCoefficient_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    changeNerveMap action n.len ⋙ changeNerveSimplexMap Target θ =
      changeNerveSimplexMap Actual θ ⋙ changeNerveMap action m.len :=
  changeNerveMap_simplex action θ

/-- The forward Segal comparison preserves the chosen intermediate
identification under the actual supported coefficient map. -/
def supportedCoefficientPaths_segal (n : ℕ) :
    supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b (n + 2) ⋙
      (evaluatedPathSegal n (changeNervePathsEquivalence Target (n + 2)).symm).functor ≅
      (evaluatedPathSegal n (sourcePathEvaluation A U names (@kept) (@trees) (@keptRelations)
        (@keptPartials) R raw (n + 2))).functor ⋙ changeNervePairMap action n :=
  evaluatedPathSegalNaturality n action
    (sourcePathEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw (n + 2))
    (changeNervePathsEquivalence Target (n + 2)).symm
    (supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b (n + 2))
    (supportedCoefficientPaths_evaluation A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw b (n + 2))

/-- The inverse Segal comparison glues using the same complete images of
the original endpoint comparisons. -/
def supportedCoefficientPaths_segal_inverse (n : ℕ) :
    (evaluatedPathSegal n (sourcePathEvaluation A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw (n + 2))).inverse ⋙
      supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b (n + 2) ≅
    changeNervePairMap action n ⋙
      (evaluatedPathSegal n (changeNervePathsEquivalence Target (n + 2)).symm).inverse :=
  evaluatedPathSegalInverseNaturality n action
    (sourcePathEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw (n + 2))
    (changeNervePathsEquivalence Target (n + 2)).symm
    (supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b (n + 2))
    (supportedCoefficientPaths_evaluation A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw b (n + 2))

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
