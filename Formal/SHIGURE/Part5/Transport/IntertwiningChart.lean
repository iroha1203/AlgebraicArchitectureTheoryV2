import Formal.SHIGURE.Part5.Transport.IntertwiningPins

/-!
# 構成14.10c　許容記録の頂点と辺の座標

## Implementation notes

モデルの担体を指定階数で読み、合成と相等性を同じ座標で比較する。
これにより、項の実現と辺の正方形を別々に検証できる。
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
open PolynomialIndexedBasisReindex PolynomialIndexedMatrixComparisons
open PolynomialTotalTerminals PolynomialIndexedNativeComparisons
namespace Intertwining
variable {D : Input k} [Algebra k R]

/-- 正規形の元の生記録。 -/
abbrev underlying (x : Record D R) := ((normal D R).symm x).val

/-- 正規形の全代数モデルを載せた頂点。 -/
abbrev node (x : Record D R) (v : D.shape.Vertex) :=
  totalAtShape (D.spec x.1) D.shape (D.same x.1) x.2.toSemantic v

/-- 正規形の実際の状態変化。 -/
abbrev path (x : Record D R) (e : D.shape.Edge) :=
  edgeAtShape (D.spec x.1) D.shape (D.same x.1) x.2.toSemantic e

/-- 頂点モデルが使う階数表示への同定。 -/
abbrev chart (x : Record D R) (v : D.shape.Vertex) (K : Type u) :=
  originalPointEquiv (D.spec x.1) D.shape (D.same x.1) K x.2.toSemantic v

variable {x y z : Record D R} {v w l : D.shape.Vertex}

/-- 全体圏の射を指定階数のベクトル上で読む。 -/
def readHom (g : node x v ⟶ node y w) (K : Type u) [CommRing K] [Algebra R K] :
    Point D x.1 v K → Point D y.1 w K :=
  (chart y w K).symm ∘ PolynomialIndexedPoints.map K g ∘ chart x v K

/-- 二つの射の間で中間頂点の階数の表示を相殺する。 -/
theorem readHom_comp (g : node x v ⟶ node y w) (h : node y w ⟶ node z l)
    (K : Type u) [CommRing K] [Algebra R K] :
    readHom (x := x) (y := z) (v := v) (w := l) (g ≫ h) K =
      readHom h K ∘ readHom g K := by
  funext p
  simp only [readHom, PolynomialIndexedPoints.map_comp, Function.comp_apply, Equiv.apply_symm_apply]

/-- 恒等射は指定した座標を変えない。 -/
theorem readHom_id (x : Record D R) (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] :
    readHom (𝟙 (node x v)) K = id := by
  funext p
  simp only [readHom, PolynomialIndexedPoints.map_id, Function.comp_apply, id_eq,
    Equiv.symm_apply_apply]

/-- 理論射と全ての代数でのベクトル作用が全体圏の射を決める。 -/
theorem readHom_ext {g h : node x v ⟶ node y w} (base : g.base = h.base)
    (he : ∀ (K : Type u) [CommRing K] [Algebra R K], readHom g K = readHom h K) : g = h := by
  apply PolynomialIndexedPoints.hom_ext base
  intro K _ _
  funext p
  have e := congrFun (he K) ((chart x v K).symm p)
  simp only [readHom, Function.comp_apply, Equiv.apply_symm_apply] at e
  exact (chart y w K).symm.injective e

/-- 生行列の評価と許容モデルの辺の評価の一致。 -/
private theorem edgeAt_evaluation (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (h : P.shape = Q) (c : CandidateDiagram P R) (e : Q.Edge)
    (K : Type u) [CommRing K] [Algebra R K] :
    edgeAt P Q h c.data e K =
      (originalPointEquiv P Q h K c.toSemantic e.2.1).symm ∘
        PolynomialIndexedPoints.map K (edgeAtShape P Q h c.toSemantic e) ∘
        originalPointEquiv P Q h K c.toSemantic e.1 := by
  cases h
  funext ⟨s,p⟩
  rfl

/-- 生記録の辺を許容部分に制限したときの正方形の縦辺。 -/
theorem step_eq (x : Record D R) (e : D.shape.Edge)
    (K : Type u) [CommRing K] [Algebra R K] :
    step (underlying x) e K = readHom (path x e) K :=
  edgeAt_evaluation (D.spec x.1) D.shape (D.same x.1) x.2 e K


end Intertwining
end SHIGURE.Transport.Constraint
