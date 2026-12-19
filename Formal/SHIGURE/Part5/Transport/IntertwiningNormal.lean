import Formal.SHIGURE.Part5.Transport.IntertwiningSquare
import Formal.SHIGURE.Part5.Transport.IntertwiningVertex
import Formal.SHIGURE.Part5.Transport.IntertwiningMarks

/-!
# 構成14.10c　正規形の比較から生の可換式を回復する

## Implementation notes

第8章の全ての比較が持つ頂点同型を読み、その作用をラベルと照合する。
逆射にも同じ計算を適用する。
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
variable {x y : Record D R} {f : Label D R x.1 y.1}

/-- 許容比較の頂点同型の全ベクトルでの作用。 -/
theorem act_normal (g : x ⟶ y) (v : D.shape.Vertex)
    (K : Type u) [CommRing K] [Algebra R K] :
    act (normalLabel D g) v K = readHom (g.toNative.vertexIso v).hom K := by
  have h := originalBasis_points D.spec D.shape D.same D.original g.toNative v K
  have e : originalBasis D.spec D.shape D.same D.original g.toNative v =
      (normalLabel D g).basis v :=
    indexedCandidateBasis_evaluation D.spec D.shape D.same D.original g v
  exact (congrArg (fun G => basisPoints _ (D.original.rank_map g.index v) G K) e.symm).trans h

/-- 許容比較から操作・量・状態・各宣言・パラメータの可換式をすべて取り出す。 -/
theorem forward_normal (t : Terms D) (g : x ⟶ y) :
    Forward t (underlying x) (underlying y) (normalLabel D g) := by
  let a := g.toNative
  let b := fun v => (a.vertexIso v).hom
  let f := normalLabel D g
  have hb : ∀ v, (b v).base = D.original.theory.map f.arrow v := a.vertex_base
  have hg : ∀ v (K : Type u) [CommRing K] [Algebra R K], act f v K = readHom (b v) K :=
    act_normal g
  refine ⟨?_,fun e => (square_iff f b hb hg e).mpr (a.square e),
    (pins_iff x y f b hg _).mpr a.shared_source,
    (pins_iff x y f b hg _).mpr a.shared_target,
    (pins_iff x y f b hg _).mpr a.fixed,(parameter_iff x y f b hg).mpr a.parameter⟩
  intro v
  exact (graph_iff_exists_vertexHom t x y f v).mpr ⟨b v,hb v,hg v⟩

/-- 許容比較の全ラベルは両方向の可換式を満たす。 -/
theorem matches_normal (t : Terms D) (g : x ⟶ y) :
    Matches t (underlying x) (underlying y) (normalLabel D g) := by
  refine ⟨forward_normal t g,?_⟩
  have h := forward_normal t (inv g)
  rw [normalLabel_inv] at h
  exact h


end Intertwining
end SHIGURE.Transport.Constraint
