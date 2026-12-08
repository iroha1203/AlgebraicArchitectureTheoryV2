import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientNestedPaths
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedMixedSimplex

/-! # Ordinal coherence of the original supported mixed square -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization FixedRetained SHIGURE.ConstrainedChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe x

section AllTheories
variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}
  (inside : U ≤ V)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (V.val i)).total (V.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "support" W:max tree:max =>
  originallyAdmitted A W names (@kept) tree (@keptRelations) (@keptPartials) R raw (coefficientImage R b raw)
local notation "presentation" n:max =>
  rawPathsEquivalence A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R raw n
local notation "transported" n:max =>
  supportedCoefficientPaths A V names (@kept) (@treesV) (@keptRelations) (@keptPartials) R raw b n
local notation "coeff" W:max tree:max =>
  originalSupportedCoefficientChange A W names (@kept) tree (@keptRelations) (@keptPartials) R raw b
local notation "restrictRaw" =>
  nestedContextRestriction A inside names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R raw
local notation "restrictCoefficients" =>
  originalSupportedNestedContext A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw (coefficientImage R b raw)

local notation "nativeSquare" =>
  originalSupportedNestedCoefficient A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw b
local notation "pathSquare" n:max =>
  originalSupportedNestedPaths A inside names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw b n
local notation "coefficientPaths" n:max =>
  transported n ⋙ changePathsToNerve (ObjectProperty.FullSubcategory (support V (@treesV))) n
local notation "pathEvaluation" n:max =>
  supportedCoefficientPaths_evaluation A V names (@kept) (@treesV) (@keptRelations)
    (@keptPartials) R raw b n

/-- Theorem 7.7: the original supported mixed path comparison commutes with
every ordinal restriction, including faces and degeneracies. This uses the
original retained-context square in the common supported target. -/
theorem originalSupportedNestedPaths_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedMixedSimplex.Commutes (fun n => presentation n) restrictRaw (coeff U (@treesU))
      (coeff V (@treesV)) restrictCoefficients (fun n => coefficientPaths n)
      (fun n => pathEvaluation n) (fun n => pathSquare n) θ :=
  EvaluatedMixedSimplex.commutes_pasting (fun n => presentation n) restrictRaw (coeff U (@treesU))
    (coeff V (@treesV)) restrictCoefficients (fun n => coefficientPaths n)
    (fun n => pathEvaluation n) nativeSquare θ

end AllTheories
end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
