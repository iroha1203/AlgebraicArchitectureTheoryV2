import Formal.SHIGURE.Part5.Transport.ReductTerms

/-!
# 構成14.10c　生記録の比較における生成辺と保持パラメータの宣言制限

## Implementation notes

設定14.9(4) で比較を制限するため、定義8.5 の配列を許容性の検査前に読む。
残した宣言の全ベクトルを元の図式で比較し、保持パラメータの名前は第8章の自然変換で戻す。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
open PolynomialSupportedTerminals PolynomialTotalTerminals
open Restriction Intertwining PolynomialIndexedNativeComparisons
namespace Reduct

variable {k R : Type u} [CommRing k] [CommRing R]

section
variable {P : PolynomialDiagramSpec k} (A : Selection P) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (x : P.RawData R)

local notation "keep" => contextRankPointsForget P A.names A.trees A.closed A.sorts A.totals
  A.quantities A.extra A.units Q same

/-- 構成14.10c の配列制限で、保持した sort における生成辺の行列は各成分を保つ。 -/
private theorem edgeAt_rawCut (e : Q.Edge) (K : Type u) [CommRing K] [Algebra R K]
    (p : Σ s, Fin (rankAtShape A.spec Q same e.1 s) → K) :
    keep K e.2.1 (edgeAt A.spec Q same (rawCut A x) e K p) =
      edgeAt P Q same x e K (keep K e.1 p) := by
  cases same
  rcases p with ⟨s, z⟩
  rfl

/-- 構成14.10c の配列制限で、残したパラメータを元の宣言名で読む補題。 -/
private theorem valueAt_rawCut (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K]
    (p : ParameterNames A.spec Q same v) :
    keep K v (valueAt A.spec Q same (rawCut A x) v K p) =
      valueAt P Q same x v K ((contextParameterNamesAtShape P A.names A.trees A.closed
        A.sorts A.totals A.quantities A.extra A.units Q same v) p).val := by
  cases same
  rcases p with ⟨⟨p, hp⟩, atVertex⟩
  subst v
  rfl

end

variable {D : Input k} (C : Plan D) {x y : Raw D R} {f : Label D R x.index y.index}

/-- 設定14.9(4) の比較の制限。元の生比較の正方形を保持した全ベクトルに適用する。 -/
theorem square (h : Forward (original C) x y f)
    (e : D.shape.Edge) (K : Type u) [CommRing K] [Algebra R K]
    (p : Point (smaller C) x.index e.1 K) :
    step (rawSelect C y) e K (act (labelSelect C f) e.1 K p) =
      act (labelSelect C f) e.2.1 K (step (rawSelect C x) e K p) := by
  have E (z : Raw D R) (q : Point (smaller C) z.index e.1 K) :
      pointForget C z.index e.2.1 K (step (rawSelect C z) e K q) =
        step z e K (pointForget C z.index e.1 K q) :=
    edgeAt_rawCut (C.atIndex z.index) D.shape (D.same z.index) z.data e K q
  apply pointForget_injective C y.index e.2.1 K
  rw [E, act_labelSelect, act_labelSelect, E]
  exact h.square e K (pointForget C x.index e.1 K p)

/-- 設定14.9(4) の比較の制限。元の生比較が保つ値を、翻訳と可換する宣言名で読む。 -/
theorem parameter (h : Forward (original C) x y f)
    (K : Type u) [CommRing K] [Algebra R K] (v : D.shape.Vertex)
    (p : ParameterNames ((smaller C).spec x.index) D.shape (D.same x.index) v) :
    act (labelSelect C f) v K (value (rawSelect C x) v K p) =
      value (rawSelect C y) v K ((smaller C).original.parameter.map f.arrow v p) := by
  let N := indexedContextParameterNamesForget D.spec D.shape D.same D.original
    (fun i => (C.atIndex i).names) (fun i => (C.atIndex i).trees)
    (fun i => (C.atIndex i).closed) (fun i => (C.atIndex i).sorts)
    (fun i => (C.atIndex i).totals) (fun i => (C.atIndex i).quantities)
    (fun i => (C.atIndex i).extra) (fun i => (C.atIndex i).units) C.support v
  have E (z : Raw D R)
      (q : ParameterNames ((smaller C).spec z.index) D.shape (D.same z.index) v) :
      pointForget C z.index v K (value (rawSelect C z) v K q) =
        value z v K (N.app z.index q) :=
    valueAt_rawCut (C.atIndex z.index) D.shape (D.same z.index) z.data v K q
  apply pointForget_injective C y.index v K
  rw [act_labelSelect, E, E]
  exact (h.parameter K v (N.app x.index p)).trans
    (congrArg (value y v K) (congrFun (N.naturality f.arrow) p).symm)

end Reduct
end SHIGURE.Transport.Constraint
