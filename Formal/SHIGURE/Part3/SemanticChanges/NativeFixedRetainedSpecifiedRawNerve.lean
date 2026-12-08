import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawComparisons
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsReindex
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveLowDegrees

/-! # Raw specified tensor paths and the actual retained fixed theory nerve -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges
universe x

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
  (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)

local notation "Actual" => Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "evaluate" =>
  rawEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data

/-- Finite paths in the original independent raw changes and endpoint comparisons. -/
abbrev RawPaths (n : ℕ) := GeneralChangePath evaluate n

/-- Degree zero reads the actual models and all of their native fixed isomorphisms. -/
def rawNerveZero : ChangeNerveGroupoid Actual 0 ≌ ModelGroupoid Actual := changeNerveZeroEquivalence _

/-- Degree one reads the whole original raw changes and their independent comparisons. -/
def rawNerveOne : ChangeNerveGroupoid Actual 1 ≌
    RawGroupoid A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data :=
  (changeNerveOneEquivalence Actual).trans
    (rawEquivalence A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data).symm

/-- Complete raw paths present the actual finite nerve in every degree. -/
def rawPathsEquivalence (n : ℕ) :
    RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data n ≌
      ChangeNerveGroupoid Actual n :=
  (changePathsReindex evaluate n).asEquivalence.trans (changeNervePathsEquivalence Actual n).symm

/-- The comparison retains the original edges, endpoint witnesses, and path morphisms. -/
theorem rawPathsEquivalence_functor (n : ℕ) :
    (rawPathsEquivalence A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data n).functor =
      generalPathToChangeNerve Actual evaluate n :=
  changePathsReindex_toNerve evaluate n

/-- The long edge uses the complete composite of the original witnessed raw changes. -/
theorem rawPaths_evaluate (n : ℕ) :
    (rawPathsEquivalence A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data n).functor ⋙
      changeNerveLongEdge Actual n = generalPathEvaluate evaluate n := by
  rw [rawPathsEquivalence_functor]
  exact generalPathToChangeNerve_evaluate Actual evaluate n

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
