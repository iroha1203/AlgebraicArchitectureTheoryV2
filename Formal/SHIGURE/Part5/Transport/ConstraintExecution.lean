import Formal.SHIGURE.Part5.Transport.ConstraintDiagram

/-!
# 構成14.10c　全ての比較の実行図式への作用

## Implementation notes

生成辺の正方形を経路とその商へ延長する。比較の恒等と合成は、
商を取っても残る頂点で調べれば十分である。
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
variable (R : Type u) [CommRing R] [Algebra k R]

/-- 独立な意味図式の翻訳添字を保持した亜群。 -/
abbrev Native := IndexedSemanticDiagram D.spec (R := R)

/-- 理論同型、全ての状態同型と指定された固定条件を持つ第8章の比較。 -/
instance nativeGroupoid : Groupoid (Native D R) :=
  indexedSemanticGroupoid (R := R) D.spec D.shape D.same D.original

variable {R}

/-- 翻訳の添字の下で指定された意味図式を読む。 -/
def diagram (x : Native D R) : D.shape.Execution ⥤ TotalCategory (polynomialTotalSemantics R) :=
  run (D.spec x.1) D.shape (D.same x.1) x.2

/-- 比較の全頂点同型と生成辺の正方形から実行図式の自然同型を構成する。 -/
def diagramIso {x y : Native D R} (γ : x ⟶ y) : diagram D x ≅ diagram D y := by
  refine executionComparisonOfGenerators D.shape.NamedRelation _ _ (fun v => γ.vertexIso v) ?_
  intro v w g
  let e : D.shape.Edge := ⟨v,w,g⟩
  change (run _ _ _ x.2).map ((CategoryTheory.Quotient.functor D.shape.NamedRelation).map
    e.2.2.toPath) ≫ (γ.vertexIso e.2.1).hom = (γ.vertexIso e.1).hom ≫
      (run _ _ _ y.2).map ((CategoryTheory.Quotient.functor D.shape.NamedRelation).map e.2.2.toPath)
  rw [run_generator, run_generator]
  exact (γ.square e).symm

/-- 全ての意味比較を、指定した図式上の自然変換として読む。 -/
def diagrams (R : Type u) [CommRing R] [Algebra k R] :
    Native D R ⥤ (D.shape.Execution ⥤ TotalCategory (polynomialTotalSemantics R)) where
  obj := diagram D
  map γ := (diagramIso D γ).hom
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

end SHIGURE.Transport.Constraint
