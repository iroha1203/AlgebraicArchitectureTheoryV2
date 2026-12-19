import Formal.SHIGURE.Part5.Transport.CompatibilityPlanProjection
import Formal.SHIGURE.Part5.Transport.CompatibilityExample

/-!
# 構成14.10c　実際の二頂点記録に対する経路と理論射の照合

## Implementation notes

観測を外す既存の宣言制限で全ての元の経路を使う。生成辺はもちろん恒等経路も含め、
制限後の理論射の一致には元の代表を使える。
-/

open CategoryTheory SHIGURE
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
open SHIGURE.SemanticChanges.CompletionCandidates
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals
open DeclarationContext PolynomialTotalTerminals
open ContextFamilies
universe u v w
noncomputable section
namespace SHIGURE.Transport.Constraint.Compatibility.Supported
variable {J : Type v} [Category.{w} J] {R S : Type u} [CommRing R] [CommRing S]
open Restriction PolynomialIndexedNativeComparisons
variable {k : Type u} [CommRing k] [Algebra k R] {P : PolynomialDiagramSpec k}
open Restriction.Example RichProperWholeFixture

/-- 固定翻訳の入力で、全ての経路を指定部分として実際の保持理論を回収する。 -/
theorem all_paths (A : Plan (single P)) (x : Native (single P) R) :
    let U := A.atIndex x.1
    𝟭 _ ⋙ chosenTheory (diagramPathChoices P U.trees) (pathFamily U) =
      (CategoryTheory.Quotient.functor P.shape.NamedRelation ⋙
        Constraint.diagram (smaller A) ((narrow A R).obj x)) ⋙
          Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) :=
  plan_projection (diagramPathChoices P (A.atIndex x.1).trees) A x
    (CategoryTheory.Quotient.functor P.shape.NamedRelation) (𝟭 (Paths P.shape.Vertex))
    (pathFamily (A.atIndex x.1)) (fun _ => rfl) (fun _ => HEq.rfl)
    (fun {_ _} f => from_path (A.atIndex x.1) f)

/-- 観測だけを除く二頂点の整数記録について、実行図式が定める理論射を照合する。 -/
theorem observation_paths :
    let U := proper.atIndex Example.model.1
    𝟭 _ ⋙ chosenTheory (diagramPathChoices finiteSpec U.trees) (pathFamily U) =
      (CategoryTheory.Quotient.functor finiteSpec.shape.NamedRelation ⋙
        Constraint.diagram (smaller proper) ((narrow proper ℤ).obj Example.model)) ⋙
          Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics ℤ) :=
  all_paths proper Example.model

end SHIGURE.Transport.Constraint.Compatibility.Supported
