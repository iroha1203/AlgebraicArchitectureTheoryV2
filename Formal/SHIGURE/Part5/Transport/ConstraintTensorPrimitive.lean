import Formal.SHIGURE.Part5.Transport.ConstraintTensorShape

/-!
# 構成14.10c　同じ全行列による演算と量の保存

## Implementation notes

原始構造の一致だけを用いて、追加方程式を課す前の操作・量の項で可換性を検査する。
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

open Intertwining
variable (D : Input k) (t : Terms D) (x y : Raw D R) (f : Label (input D) R x.index y.index)

/-- 全ての点で比較行列の作用を保つ。 -/
theorem labels_act {i j : D.Index} (l : Label (input D) R i j) (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] :
    act l v K = act (labels D l) v K := rfl

/-- 操作・量の保存は同じ元の構造の上で検査できる。 -/
theorem primitive_iff :
    Primitive (terms D t) (wrap D x) (wrap D y) f ↔ Primitive t x y (labels D f) := by
  apply forall_congr'
  intro v
  change Graph (T := theory D x.index v) (W := theory D y.index v)
      (t.term f.arrow v)
      (structureAt (spec (D.spec x.index)) D.shape (D.same x.index) (packData x.data) v)
      (structureAt (spec (D.spec y.index)) D.shape (D.same y.index) (packData y.data) v)
      (act (labels D f) v) ↔ _
  rw [shape_vertex, shape_vertex]
  rfl

/-- 比較対象を元の点の型で揃えた辺。 -/
def along (z : Raw D R) (e : D.shape.Edge) (K : Type u) [CommRing K] [Algebra R K] :
    Point D z.index e.1 K → Point D z.index e.2.1 K :=
  step (wrap D z) e K

/-- 元の点で読んだ辺の写像は変わらない。 -/
theorem along_eq (z : Raw D R) (e : D.shape.Edge) (K : Type u) [CommRing K] [Algebra R K] :
    along D z e K = step z e K :=
  shape_step (D.spec z.index) D.shape (D.same z.index) z.data K e

/-- 各辺の全ベクトル上の正方形は一致する。 -/
theorem step_iff (e : D.shape.Edge) (K : Type u) [CommRing K] [Algebra R K]
    (p : Point D x.index e.1 K) :
    step (wrap D y) e K (act f e.1 K p) = act f e.2.1 K (step (wrap D x) e K p) ↔
      step y e K (act (labels D f) e.1 K p) = act (labels D f) e.2.1 K (step x e K p) := by
  change along D y e K (act (labels D f) e.1 K p) =
    act (labels D f) e.2.1 K (along D x e K p) ↔ _
  rw [along_eq, along_eq]

/-- 保持したパラメータの保存式も一致する。 -/
theorem value_iff (K : Type u) [CommRing K] [Algebra R K] (v : D.shape.Vertex)
    (p : ParameterNames (D.spec x.index) D.shape (D.same x.index) v) :
    act f v K (value (wrap D x) v K p) =
        value (wrap D y) v K (D.original.parameter.map f.arrow v p) ↔
      act (labels D f) v K (value x v K p) = value y v K (D.original.parameter.map f.arrow v p) := by
  have eq (z : Raw D R) (q : ParameterNames (D.spec z.index) D.shape (D.same z.index) v) :
      value (wrap D z) v K q = value z v K q :=
    shape_value (D.spec z.index) D.shape (D.same z.index) z.data v K q
  rw [eq x, eq y, labels_act D f]


end Tensor
end SHIGURE.Transport.Constraint
