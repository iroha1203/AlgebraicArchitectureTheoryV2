import Formal.SHIGURE.Part5.Transport.ConstraintTensorRawMatches
import Formal.SHIGURE.Part5.Transport.IntertwiningRestriction
import Formal.SHIGURE.Part5.Transport.ConstraintFixed

/-!
# 構成14.10c　多重線形な記録の規則と条件付き解

## Implementation notes

生の規則から許容部分に移るときの関手を照合する。定理14.10 の適用先で、同じ係数変更が実行図式の同定と値に現れることを示す。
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
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open PolynomialIndexedNativeComparisons
namespace Tensor
variable [Algebra k R] [Algebra k S] [Algebra k U]
open Intertwining
variable (D : Input k) (b : R →ₐ[k] S)

/-- 設定14.9(1) の生の規則に対する輸送の許容部分は正規形の関手に一致する。 -/
theorem raw_admitted (t : Terms D) (h : Coherent t R) (g : Coherent t S) :
    letI : Groupoid.{u}
        ((rawData (input D) R).Data (indexedDiagramRuleShape (input D).spec).outputType) :=
      rawGroupoid (input D) (terms D t) (coherent h)
    letI : Groupoid.{u}
        ((rawData (input D) S).Data (indexedDiagramRuleShape (input D).spec).outputType) :=
      rawGroupoid (input D) (terms D t) (coherent g)
    expand (input D) (terms D t) (coherent h) ⋙
        (rawReading (input D) (terms D t) (coherent h) (coherent g) b).admitted =
      send (input D) b ⋙ expand (input D) (terms D t) (coherent g) :=
  expand_change (input D) (terms D t) (coherent h) (coherent g) b

universe v w
variable {n m : ℕ} (e : D.shape.Edge) (o : Observation (input D) n m) (p : EndpointChoice)
    (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R))) (V : Region k m)
    {K : Type v} [Category.{w} K] (i : K ⥤ D.shape.Execution)
    (d : K ⥤ TotalCategory (polynomialTotalSemantics R))

/-- 任意の固定同定付き解の係数変更は、全成分を移した記録、移した同定、移した評価値を持つ。 -/
theorem solution_image (x : WithFixed (input D) e o p a V i d) :
    let y := (fixedSolutions (input D) e o p a V b i d).obj x
    Tensor.underlying D y.fst.fst.fst.obj =
        (send D b).obj (Tensor.underlying D x.fst.fst.fst.obj) ∧
      y.iso = (partialIso (input D) e o p a V b i).app x.fst ≪≫
        CategoryTheory.Functor.isoWhiskerRight x.iso (totalFunctor b.toRingHom) ∧
      y.fst.snd.as.val = values b.toRingHom x.fst.snd.as.val :=
  ⟨rfl, fixed_iso (input D) e o p a V b i d x,
    (solutions_obj (input D) e o p a V b x.fst).2.2⟩


end Tensor
end SHIGURE.Transport.Constraint
