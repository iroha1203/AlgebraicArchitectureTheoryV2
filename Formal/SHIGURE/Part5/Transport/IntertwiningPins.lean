import Formal.SHIGURE.Part5.Transport.IntertwiningGraph

/-!
# 構成14.10c　辺・固定名・保持値の比較

## Implementation notes

共有 sort と固定名にはその全ベクトルを付ける。保持パラメータでは記録上の指定値を読み、
固定同定の行列と逆行列は、元の生成辺についての正方形で扱う。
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

/-- 頂点のタグを変えながら生の行列を作用させる。 -/
def edgeAt (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (h : P.shape = Q) (x : P.RawData R) (e : Q.Edge)
    (K : Type u) [CommRing K] [Algebra R K] :
    (Σ s, Fin (rankAtShape P Q h e.1 s) → K) → Σ s, Fin (rankAtShape P Q h e.2.1 s) → K := by
  cases h
  exact fun p => ⟨(P.interpretation e).onSort p.1,(x.matrices e).toNatural.app K p.1 p.2⟩

/-- 記録が保持するベクトルを実際のパラメータの sort で読む。 -/
def valueAt (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (h : P.shape = Q) (x : P.RawData R) (v : Q.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] (p : ParameterNames P Q h v) :
    Σ s, Fin (rankAtShape P Q h v s) → K := by
  cases h
  rcases p with ⟨p,hp⟩
  subst v
  exact ⟨P.parameterSort p, fun j => algebraMap R K (x.parameters p j)⟩

variable {D : Input k}

/-- 同じ辺の両側で比較行列を作用させるための全ベクトル写像。 -/
abbrev step (x : Raw D R) (e : D.shape.Edge) (K : Type u) [CommRing K] [Algebra R K] :=
  edgeAt (D.spec x.index) D.shape (D.same x.index) x.data e K

/-- 保持値の読み取り。 -/
abbrev value (x : Raw D R) (v : D.shape.Vertex) (K : Type u) [CommRing K] [Algebra R K] :=
  valueAt (D.spec x.index) D.shape (D.same x.index) x.data v K

/-- 一種類の固定名の全ベクトルと可換する条件。 -/
def Pins {i j : D.Index} (f : Label D R i j)
    {N : D.Index → D.shape.Vertex → Type u}
    {pos : (a : D.Index) → (v : D.shape.Vertex) → N a v →
      (theory D a v).obj.signature.SortType}
    (A : OriginalNameIndex D.spec D.shape D.same D.original.theory N pos) : Prop :=
  ∀ (K : Type u) [CommRing K] [Algebra R K] (v : D.shape.Vertex)
    (p : ((A.toRankedLabels D.original.rank_map v).vectors K).obj i),
    act f v K ⟨pos i v p.1,p.2⟩ =
      let q := ((A.toRankedLabels D.original.rank_map v).vectors K).map f.arrow p
      ⟨pos j v q.1,q.2⟩

/-- 定義8.1 の比較の一方向。Law・許容性・特殊化後の比較は仮定しない。 -/
structure Forward (t : Terms D) (x y : Raw D R) (f : Label D R x.index y.index) : Prop where
  /-- 全原始操作と量の可換性。 -/
  primitive : Primitive t x y f
  /-- すべての状態写像との可換性。 -/
  square (e : D.shape.Edge) (K : Type u) [CommRing K] [Algebra R K]
      (p : Point D x.index e.1 K) :
    step y e K (act f e.1 K p) = act f e.2.1 K (step x e K p)
  /-- 共有する入力の固定。 -/
  source : Pins f D.original.sharedSource
  /-- 共有する出力の固定。 -/
  target : Pins f D.original.sharedTarget
  /-- 固定宣言の全ベクトルの固定。 -/
  fixed : Pins f D.original.fixed
  /-- パラメータの値の保存。 -/
  parameter (K : Type u) [CommRing K] [Algebra R K] (v : D.shape.Vertex)
      (p : ParameterNames (D.spec x.index) D.shape (D.same x.index) v) :
    act f v K (value x v K p) = value y v K (D.original.parameter.map f.arrow v p)

/-- 原始構造の同型、各辺と全ての固定データの可換性を両方向で判定する。 -/
def Matches (t : Terms D) (x y : Raw D R) (f : Label D R x.index y.index) : Prop :=
  Forward t x y f ∧ Forward t y x f.symm


end Intertwining
end SHIGURE.Transport.Constraint
