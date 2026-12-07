import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedNerveChains
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsReindex
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveLowDegrees
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSegal
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSimplicial

/-! # Original fixed Copying paths and the actual simplicial change nerve

## Implementation notes

The general path representation retains both endpoint identifications on
every edge. This lets the Segal equivalence keep the intermediate
isomorphism when the two original endpoint models are independently
presented.
-/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory SHIGURE.ConstrainedChanges

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)
  (data : SheafStructure K (Scheme.zariskiTopology.over R.unop))

/-- The simplicial object is defined in the actual native fixed total
category, including composition of noninvertible horizontal H. -/
def fixedNerveSimplicial := changeNerve (FixedTotal D names data)

/-- In degree zero only the original actual models and their isomorphisms remain. -/
def fixedNerveZero : FixedNerve D names data 0 ≌ ModelGroupoid (FixedTotal D names data) :=
  changeNerveZeroEquivalence _

/-- Degree one recovers the entire original fixed raw change groupoid. -/
def fixedNerveOne : FixedNerve D names data 1 ≌ FixedRawGroupoid D names data :=
  (changeNerveOneEquivalence (FixedTotal D names data)).trans (fixedRawEquivalence D names data).symm

/-- The actual Segal comparison retains the specified intermediate gluing isomorphism. -/
def fixedNerveSegal (n : ℕ) (hn : 2 ≤ n) :
    FixedNerve D names data n ≌ ChangeNervePair (FixedTotal D names data) (n - 2) :=
  changeNerveSegal _ n hn

/-- Every original raw path includes its original primitive edges and the
specified isomorphisms identifying their intermediate endpoints. -/
abbrev FixedRawPaths (n : ℕ) :=
  GeneralChangePath (fixedRawEvaluation D names data) n

/-- Read the whole native comparison along the given original raw path. -/
abbrev fixedRawPathsEvaluation (n : ℕ) :
    FixedRawPaths D names data n ⥤ ChangeNervePaths (FixedTotal D names data) n :=
  changePathsReindex (fixedRawEvaluation D names data) n

/-- The original paths and complete path comparisons present the actual
nerve in all degrees. -/
def fixedRawPathsEquivalence (n : ℕ) : FixedRawPaths D names data n ≌ FixedNerve D names data n :=
  (fixedRawPathsEvaluation D names data n).asEquivalence.trans
    (changeNervePathsEquivalence (FixedTotal D names data) n).symm

/-- The evaluation functor reads the original edges and the actual chosen identifications. -/
theorem fixedRawPathsEquivalence_functor (n : ℕ) :
    (fixedRawPathsEquivalence D names data n).functor =
      generalPathToChangeNerve (FixedTotal D names data) (fixedRawEvaluation D names data) n :=
  changePathsReindex_toNerve (fixedRawEvaluation D names data) n

/-- Each successive step adds an original fixed change by the actual
two-fiber product, retaining its intermediate isomorphism. -/
theorem fixedRawPaths_step (n : ℕ) :
    Nonempty (FixedRawPaths D names data (n + 1) ≌ CategoryTheory.Limits.CategoricalPullback
      (generalPathTarget (fixedRawEvaluation D names data) n)
      (fixedRawEvaluation D names data ⋙ source (FixedTotal D names data))) :=
  generalPath_step_equivalence (fixedRawEvaluation D names data) n

/-- The equivalence evaluates the whole actual long composite, including
both endpoint comparison isomorphisms. -/
theorem fixedRawPaths_evaluate (n : ℕ) :
    (fixedRawPathsEquivalence D names data n).functor ⋙
      changeNerveLongEdge (FixedTotal D names data) n =
      generalPathEvaluate (fixedRawEvaluation D names data) n := by
  rw [fixedRawPathsEquivalence_functor]
  exact generalPathToChangeNerve_evaluate (FixedTotal D names data) (fixedRawEvaluation D names data) n

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
