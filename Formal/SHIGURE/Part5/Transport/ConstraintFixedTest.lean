import Formal.SHIGURE.Part5.Transport.ConstraintFixed
import Formal.SHIGURE.Part5.Transport.ConstraintSolutionTest

/-!
# 構成14.10c　固定図式を持つ二乗の例

## Implementation notes

任意の部分図式について、二乗図式を実際に制限したものを固定する。
始域と終域のいずれを指定しても、同定を含む解が二元体へ移る。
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
namespace Test
open GeneralQuadraticExamples ActualModelExamples BoundedPrimitiveBasicExamples
open MvPolynomial

open PolynomialTotalTerminals

variable (p : EndpointChoice)
universe v w
variable {K : Type v} [Category.{w} K] (i : K ⥤ problem.shape.Execution)

/-- 整数上の二乗図式から選んだ固定部分。 -/
def chosen : K ⥤ TotalCategory (polynomialTotalSemantics ℤ) :=
  (project problem homEdge testRead p (anchor p) condition ⋙ select problem i ℤ).obj (witness p)

/-- 固定部分の同定を持つ条件付き解。 -/
def chosenSolution :
    WithFixed problem homEdge testRead p (anchor p) condition i (chosen p i) :=
  endpointFiberObj _ _ (witness p) (Iso.refl _)

/-- 二元体への係数変更で同定も保持した解。 -/
def chosenModTwo :
    WithFixed problem homEdge testRead p ((totalFunctor reduce.toRingHom).core.obj (anchor p))
      condition i (chosen p i ⋙ totalFunctor reduce.toRingHom) :=
  (fixedSolutions problem homEdge testRead p (anchor p) condition reduce i
    (chosen p i)).obj (chosenSolution p i)

end Test

end SHIGURE.Transport.Constraint
