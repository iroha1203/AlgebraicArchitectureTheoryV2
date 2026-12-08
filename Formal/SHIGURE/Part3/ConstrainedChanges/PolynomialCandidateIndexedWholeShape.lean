import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalComparisons

/-! # Exact reindexing of entire comparisons onto the original common shape -/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateCommonShape

open CategoryTheory SemanticChanges.CompletionCandidates

variable {A B S : FiniteDiagramPresentation.{u}} (a : A = S) (b : B = S)

/-- Reindex the whole natural isomorphism without changing any of its
original path maps. Equality elimination is done on shapes before
specializing their models or original theorem data. -/
def wholeIsoAtCommonShapeEquiv {C : Type v} [Category.{w} C]
    (F : A.Execution ⥤ C) (G : B.Execution ⥤ C) :
    (F ≅ (executionOfEq (a.trans b.symm)).functor ⋙ G) ≃
      ((executionOfEq a.symm).functor ⋙ F ≅ (executionOfEq b.symm).functor ⋙ G) := by
  cases a
  cases b
  exact Equiv.refl _

/-- The common-shape isomorphism retains the original component at each
vertex, including its inverse. -/
theorem wholeIsoAtCommonShapeEquiv_app {C : Type v} [Category.{w} C]
    (F : A.Execution ⥤ C) (G : B.Execution ⥤ C)
    (c : F ≅ (executionOfEq (a.trans b.symm)).functor ⋙ G) (z : A.Vertex) :
    HEq (((wholeIsoAtCommonShapeEquiv a b F G) c).app
      ((Quotient.functor S.NamedRelation).obj ((quiverOfEq a).obj z)))
      (c.app ((Quotient.functor A.NamedRelation).obj z)) := by
  cases a
  cases b
  rfl

variable {C : Type v} [Category.{w} C] (F : A.Execution ⥤ C) (G : B.Vertex ⥤q C)
    (g : B.RespectsRelations (Paths.lift G))
    (restricted : A.RespectsRelations (Paths.lift (quiverOfEq (a.trans b.symm) ⋙q G)))

/-- Align the actual target action used in whole-Hom descent with the
common-shape diagram of the indexed native groupoid. Both original
relation witnesses are accepted unchanged. -/
def descendedIsoAtCommonShapeEquiv :
    (F ≅ A.descend (Paths.lift (quiverOfEq (a.trans b.symm) ⋙q G)) restricted) ≃
      ((executionOfEq a.symm).functor ⋙ F ≅ (executionOfEq b.symm).functor ⋙ B.descend (Paths.lift G) g) := by
  cases a
  cases b
  exact Equiv.refl _

/-- The alignment leaves each actual original vertex isomorphism intact. -/
theorem descendedIsoAtCommonShapeEquiv_app
    (c : F ≅ A.descend (Paths.lift (quiverOfEq (a.trans b.symm) ⋙q G)) restricted) (z : A.Vertex) :
    HEq (((descendedIsoAtCommonShapeEquiv a b F G g restricted) c).app
        ((Quotient.functor S.NamedRelation).obj ((quiverOfEq a).obj z)))
      (c.app ((Quotient.functor A.NamedRelation).obj z)) := by
  cases a
  cases b
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateCommonShape
