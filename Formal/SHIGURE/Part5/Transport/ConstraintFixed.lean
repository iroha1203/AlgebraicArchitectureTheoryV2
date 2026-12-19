import Formal.SHIGURE.Part5.Transport.ConstraintSelect
import Formal.SHIGURE.Part5.Transport.ConstraintSolutions
import Formal.SHIGURE.Part5.Transport.SolutionFixed

/-!
# 構成14.10c　固定図式付き解の輸送

## Implementation notes

解族から許容記録を取り出した後で、指定された部分図式の同定を取り付ける。
同定成分には実行図式の標準比較と元の同定の係数変更を続けて用いる。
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
variable {m n : ℕ} (e : D.shape.Edge) (o : Observation D n m) (p : EndpointChoice)
    (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
    (V : Region k m) (b : R →ₐ[k] S)

universe v w
variable {K : Type v} [Category.{w} K] (i : K ⥤ D.shape.Execution)
    (d : K ⥤ TotalCategory (polynomialTotalSemantics R))

/-- 条件付き解から許容記録に戻す。 -/
def project : Sol D e o p a V ⥤ Admitted D R :=
  CategoryTheory.Limits.CategoricalPullback.π₁ _ _ ⋙
    CategoryTheory.Limits.CategoricalPullback.π₁ _ _

/-- 部分図式に対して実際の同定を一つ指定した解。 -/
abbrev WithFixed := EndpointFiber (project D e o p a V ⋙ select D i R) d

/-- 解族関手に沿う部分図式の比較。 -/
def partialIso :
    solutions D e o p a V b ⋙
        (project D e o p ((totalFunctor b.toRingHom).core.obj a) V ⋙ select D i S) ≅
      (project D e o p a V ⋙ select D i R) ⋙
        (CategoryTheory.Functor.whiskeringRight K _ _).obj (totalFunctor b.toRingHom) :=
  CategoryTheory.Functor.isoWhiskerLeft (project D e o p a V) (selectIso D i b)

/-- 解と部分図式と同定を同時に運ぶ関手。 -/
def fixedSolutions :
    WithFixed D e o p a V i d ⥤ WithFixed D e o p ((totalFunctor b.toRingHom).core.obj a)
      V i (d ⋙ totalFunctor b.toRingHom) :=
  fixedDiagramMap (solutions D e o p a V b) (totalFunctor b.toRingHom)
    (partialIso D e o p a V b i) d

/-- 同定を全頂点で同時に運ぶ式。 -/
theorem fixed_iso (x : WithFixed D e o p a V i d) :
    ((fixedSolutions D e o p a V b i d).obj x).iso =
      (partialIso D e o p a V b i).app x.fst ≪≫
        CategoryTheory.Functor.isoWhiskerRight x.iso (totalFunctor b.toRingHom) :=
  fixedDiagramMap_iso (solutions D e o p a V b) (totalFunctor b.toRingHom)
    (partialIso D e o p a V b i) d x

end SHIGURE.Transport.Constraint
