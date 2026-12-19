import Formal.SHIGURE.Part5.Transport.ConstraintInput
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalPolynomialCoefficientExecution

/-!
# 構成14.10c　翻訳添字を持つ記録の実行図式

## Implementation notes

各表示の図式形が共通の図式形に一致することを用いて、関係による商を
取った実行圏上の射を読む。生成辺の成分は第8章の全圏の実際の意味射となる。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)

open PolynomialTotalTerminals

variable (P : PolynomialDiagramSpec k) (G : FiniteDiagramPresentation.{u}) (same : P.shape = G)
    (x : SemanticDiagram P R)

/-- 共通の図式形の実行圏から全圏への射の作用。 -/
def runMap {v w : G.Execution} (h : v ⟶ w) :
    totalAtShape P G same x v.as ⟶ totalAtShape P G same x w.as := by
  subst G
  exact (originalPolynomialExecutionDiagram P x).map h

/-- 全ての関係を既に課した実行図式。 -/
def run : G.Execution ⥤ TotalCategory (polynomialTotalSemantics R) where
  obj v := totalAtShape P G same x v.as
  map h := runMap P G same x h
  map_id v := by
    subst G
    exact (originalPolynomialExecutionDiagram P x).map_id v
  map_comp h l := by
    subst G
    exact (originalPolynomialExecutionDiagram P x).map_comp h l

/-- 共通の図式形の生成辺での計算式。 -/
theorem run_generator (e : G.Edge) :
    (run P G same x).map ((CategoryTheory.Quotient.functor G.NamedRelation).map e.2.2.toPath) =
      edgeAtShape P G same x e := by
  subst G
  exact originalPolynomialExecutionGenerator_edgeAtShape P x e

end SHIGURE.Transport.Constraint
