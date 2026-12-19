import Formal.SHIGURE.Part5.Transport.CompatibilitySameProgram
import Formal.SHIGURE.Part5.Transport.ConstraintDiagram

/-!
# 構成14.10c　第8章の原始経路の代表を使って制限後の理論射を求める

## Implementation notes

生成辺では元の翻訳を制限した代表を読む。経路圏からの関手の一意性を使い、関係で割った実行図式の全経路に延長する。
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
variable (A : Selection P)

/-- 元の各頂点の関係記号は空。 -/
instance pathsRel (trees : DiagramPathTrees P) (i : Paths P.shape.Vertex) :
    IsEmpty ((diagramPathChoices P trees).presentation i).signature.Rel :=
  P.relationEmpty i

/-- 元の各頂点の部分演算は空。 -/
instance pathsPartial (trees : DiagramPathTrees P) (i : Paths P.shape.Vertex) :
    IsEmpty ((diagramPathChoices P trees).presentation i).signature.Partial :=
  P.partialEmpty i

/-- 保持する宣言を元の経路圏の全ての頂点に配置する。 -/
def pathFamily : (diagramPathChoices P A.trees).ClosedContextFamily :=
  ⟨fun v => A.names v, A.closed⟩

/-- 宣言を残した理論図式は生成辺とその全ての合成で、実際の制限後の図式の理論射を返す。 -/
theorem path_theory (y : SemanticDiagram A.spec R) :
    chosenTheory (diagramPathChoices P A.trees) (pathFamily A) =
      CategoryTheory.Quotient.functor P.shape.NamedRelation ⋙
        run A.spec P.shape rfl y ⋙
          Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R) := by
  refine Paths.ext_functor (funext fun v => kept_eq A v) ?_
  intro v w f
  let e : P.shape.Edge := ⟨v,w,f⟩
  change _ = eqToHom (kept_eq A v) ≫
    ((run A.spec P.shape rfl y).map
      ((CategoryTheory.Quotient.functor P.shape.NamedRelation).map e.2.2.toPath)).base ≫
        eqToHom (kept_eq A w).symm
  rw [run_generator]
  exact same_program (kept_eq A v) (kept_eq A w)
    (diagramSelectedEdge P A.names A.trees A.closed e)
    (diagramSelectedEquationEdge P A.names A.trees A.closed e) HEq.rfl HEq.rfl

end SHIGURE.Transport.Constraint.Compatibility.Supported
