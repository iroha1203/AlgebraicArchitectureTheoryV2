import Formal.SHIGURE.Part5.Transport.ConstraintDiagramChange
import Formal.SHIGURE.Part5.Transport.ConstraintMeaning

/-!
# 構成14.10c　指定部分を取る操作と係数変更

## Implementation notes

翻訳添字と行列を含む候補を評価し、同じ実行図式上で指定部分に制限する。
全体の係数比較に前合成して、任意の選択の下で比較の自然性を保つ。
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

/-- 各候補を全ての代数上の独立な意味図式に移す。 -/
def realize (R : Type u) [CommRing R] [Algebra k R] : Record D R ⥤ Native D R :=
  indexedCandidateEvaluation (R := R) D.spec D.shape D.same D.original

/-- 行列比較からの実現と意味図式の係数変更との比較。 -/
def realizeIso (b : R →ₐ[k] S) :
    send D b ⋙ realize D S ≅ realize D R ⋙ move D b :=
  (show realize D R ⋙ move D b ≅ send D b ⋙ realize D S from
    indexedCandidateCoefficientEvaluationIso D.spec D.shape D.same D.original b).symm

/-- 許容記録の全実行図式。 -/
def all (R : Type u) [CommRing R] [Algebra k R] :
    Admitted D R ⥤ (D.shape.Execution ⥤ TotalCategory (polynomialTotalSemantics R)) :=
  forget D R ⋙ realize D R ⋙ diagrams D R

/-- 全図式の係数比較は全ての比較行列に自然。 -/
def allIso (b : R →ₐ[k] S) :
    (reading D b).admitted ⋙ all D S ≅ all D R ⋙
      (CategoryTheory.Functor.whiskeringRight D.shape.Execution _ _).obj
        (totalFunctor b.toRingHom) :=
  CategoryTheory.Functor.isoWhiskerLeft (forget D R)
    (CategoryTheory.Functor.isoWhiskerRight (realizeIso D b) (diagrams D S) ≪≫
     CategoryTheory.Functor.isoWhiskerLeft (realize D R) (diagramNatural D b))

universe v w
variable {K : Type v} [Category.{w} K] (i : K ⥤ D.shape.Execution)

/-- 固定する部分図式を指定する関手に沿って成分を選ぶ。 -/
def select (R : Type u) [CommRing R] [Algebra k R] :
    Admitted D R ⥤ (K ⥤ TotalCategory (polynomialTotalSemantics R)) :=
  all D R ⋙ (CategoryTheory.Functor.whiskeringLeft K _ _).obj i

/-- 部分図式でも同じ頂点比較を用いる。 -/
def selectIso (b : R →ₐ[k] S) :
    (reading D b).admitted ⋙ select D i S ≅ select D i R ⋙
      (CategoryTheory.Functor.whiskeringRight K _ _).obj (totalFunctor b.toRingHom) :=
  CategoryTheory.Functor.isoWhiskerRight (allIso D b)
    ((CategoryTheory.Functor.whiskeringLeft K _ _).obj i)

end SHIGURE.Transport.Constraint
