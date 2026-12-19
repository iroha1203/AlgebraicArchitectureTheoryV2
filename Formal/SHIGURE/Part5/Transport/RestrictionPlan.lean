import Formal.SHIGURE.Part5.Transport.ConstraintRawRules
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramProperTerminals

/-!
# 構成14.10c　係数配列を制限する宣言文脈

## Implementation notes

第8章の宣言支持を指定する。閉性を実行経路の導出に課し、残す固定宣言・追加条件を
係数環の選択から独立に取る。翻訳間の比較を制限する入力にも同じ文脈を用いる。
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
namespace Restriction
variable [Algebra k R] [Algebra k S] [Algebra k U]

/-- 元の翻訳を固定したときに残す宣言と支持。 -/
structure Selection (P : PolynomialDiagramSpec k) where
  /-- 各頂点で残す宣言。 -/
  names : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v)
  /-- 実行経路の代表と導出。 -/
  trees : DiagramPathTrees P
  /-- 宣言制限に対する経路の支持。 -/
  closed : (diagramPathChoices P trees).Closed (fun v => names v)
  /-- 固定する sort を全て残す。 -/
  sorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (names (P.fixedVertex f)).declarations
  /-- 固定する操作を全て残す。 -/
  totals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (names (P.fixedVertex f)).declarations
  /-- 固定する量を全て残す。 -/
  quantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (names (P.fixedVertex f)).declarations
  /-- 追加等式に現れる座標を残す。 -/
  extra : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P names
  /-- 単元条件に現れる座標を残す。 -/
  units : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P names

/-- 制限後の第8章の多項式表示。 -/
def Selection.spec {P : PolynomialDiagramSpec k} (C : Selection P) : PolynomialDiagramSpec k :=
  supportedDiagramSpec P C.names C.trees C.closed C.sorts C.totals C.quantities C.extra C.units

/-- 添字比較とともに指定する宣言制限。 -/
structure Plan (D : Input k) where
  /-- 翻訳別の制限。 -/
  atIndex : (i : D.Index) → Selection (D.spec i)
  /-- 添字間の比較の代表の支持と名前の整合性。 -/
  support : IndexedContextInput D.spec D.shape D.same D.original (fun i => (atIndex i).names)

variable {D : Input k} (C : Plan D)

/-- 同じ翻訳添字で選択した各表示と、元の比較からの制限。 -/
def smaller : Input k where
  Index := D.Index
  groupoid := D.groupoid
  spec i := (C.atIndex i).spec
  shape := D.shape
  same := D.same
  original := indexedContextOriginalDiagramIndex D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support

end Restriction
end SHIGURE.Transport.Constraint
