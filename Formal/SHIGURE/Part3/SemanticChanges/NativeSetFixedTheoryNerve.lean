import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryNerveChains
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsReindex
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveLowDegrees
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSegal
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSimplicial

/-! # Theorem 7.7 for actual fixed Set theories

The nerve has the actual total category of arbitrary allowed fixed Set
theory indices. The iterated two-fiber product can use the original raw
comparison objects. Its equivalence respects entire path comparisons
and evaluates the same actual composite.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable (I : J ⥤ ClosedFixedTheory K) (D : Structure K)

/-- All changes in the original varying fixed-model row. -/
abbrev Nerve (n : ℕ) := ChangeNerveGroupoid (TotalCategory (semantics I D)) n

/-- The entire simplicial object uses the actual model category, with its
usual adjacent composition, end omission and identity insertion. -/
def nerveSimplicial := changeNerve (TotalCategory (semantics I D))

/-- Degree zero is precisely the model groupoid of the original row. -/
def nerveZero : Nerve I D 0 ≌ ModelGroupoid (TotalCategory (semantics I D)) :=
  changeNerveZeroEquivalence _

/-- Degree one is precisely the whole original raw change groupoid. -/
def nerveOne : Nerve I D 1 ≌ RawGroupoid I D :=
  (changeNerveOneEquivalence (TotalCategory (semantics I D))).trans (rawEquivalence I D).symm

/-- In every degree at least two the specified intermediate isomorphism
is retained by the actual Segal equivalence. -/
def nerveSegal (n : ℕ) (hn : 2 ≤ n) :
    Nerve I D n ≌ ChangeNervePair (TotalCategory (semantics I D)) (n - 2) :=
  changeNerveSegal _ n hn

/-- The finite two-fiber product of the original comparison presentations. -/
abbrev RawPaths (n : ℕ) := GeneralChangePath (rawEvaluation I D) n

/-- Every raw path comparison evaluates its complete rule comparisons. -/
abbrev rawPathsEvaluation (n : ℕ) :
    RawPaths I D n ⥤ ChangeNervePaths (TotalCategory (semantics I D)) n :=
  changePathsReindex (rawEvaluation I D) n

/-- All original raw paths, with their actual intermediate
identifications, describe the nerve in every degree. -/
def rawPathsEquivalence (n : ℕ) : RawPaths I D n ≌ Nerve I D n :=
  (rawPathsEvaluation I D n).asEquivalence.trans
    (changeNervePathsEquivalence (TotalCategory (semantics I D)) n).symm

/-- The raw path equivalence evaluates precisely the supplied raw edges and
their endpoint identifications, on objects and whole comparisons. -/
theorem rawPathsEquivalence_functor (n : ℕ) :
    (rawPathsEquivalence I D n).functor =
      generalPathToChangeNerve (TotalCategory (semantics I D)) (rawEvaluation I D) n :=
  changePathsReindex_toNerve (rawEvaluation I D) n

/-- The iterated two-fiber products retain the original whole change
groupoid and the original intermediate identification at each step. -/
theorem rawPaths_step (n : ℕ) :
    Nonempty (RawPaths I D (n + 1) ≌ CategoricalPullback
      (generalPathTarget (rawEvaluation I D) n)
      (rawEvaluation I D ⋙ source (TotalCategory (semantics I D)))) :=
  generalPath_step_equivalence (rawEvaluation I D) n

/-- The equivalence gives the exact actual long composite functor,
including the complete comparison of the endpoints. -/
theorem rawPaths_evaluate (n : ℕ) :
    (rawPathsEquivalence I D n).functor ⋙ changeNerveLongEdge (TotalCategory (semantics I D)) n =
      generalPathEvaluate (rawEvaluation I D) n := by
  rw [rawPathsEquivalence_functor]
  exact generalPathToChangeNerve_evaluate (TotalCategory (semantics I D)) (rawEvaluation I D) n

end SHIGURE.SemanticChanges.NativeSetFixedTheory
