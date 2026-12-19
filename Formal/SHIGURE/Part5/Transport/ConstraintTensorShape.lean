import Formal.SHIGURE.Part5.Transport.ConstraintTensorLabel

/-!
# 構成14.10c　同じ形の下での係数の読み替え

## Implementation notes

翻訳の添字により図式の頂点の型を移送する際、追加方程式に依存しない構造を揃える。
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
variable (P : PolynomialDiagramSpec k) (G : FiniteDiagramPresentation.{u})
  (h : P.shape = G) (x : P.RawData R) (v : G.Vertex)
  (K : Type u) [CommRing K] [Algebra R K]

omit [Algebra k R] in
/-- 頂点の原始構造は元の係数のままである。 -/
theorem shape_vertex :
    structureAt (spec P) G h (packData x) v = structureAt P G h x v := by
  subst G
  rfl

omit [Algebra k R] in
/-- 全係数代数上で辺の作用が一致する。 -/
theorem shape_step (e : G.Edge) :
    edgeAt (spec P) G h (packData x) e K = edgeAt P G h x e K := by
  subst G
  rfl

omit [Algebra k R] in
/-- 保持したベクトルの値も変わらない。 -/
theorem shape_value (p : ParameterNames P G h v) :
    valueAt (spec P) G h (packData x) v K p = valueAt P G h x v K p := by
  subst G
  rfl


end Tensor
end SHIGURE.Transport.Constraint
