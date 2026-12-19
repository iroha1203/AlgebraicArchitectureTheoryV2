import Formal.SHIGURE.Part5.Transport.IntertwiningClosure
import Formal.SHIGURE.Part5.Transport.IntertwiningChart
import Formal.SHIGURE.Part5.Transport.IntertwiningVertex

/-!
# 構成14.10c　比較行列から元の頂点同型を復元する

## Implementation notes

逆関係は理論射と全ベクトルで別々に示す。構造同型の存在を仮定せず、
二方向の原始写像の判定から同型を得る。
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

/-- 行列比較の逆との合成は指定された頂点の恒等射。 -/
private theorem along_inverse {v : D.shape.Vertex}
    (g : node x v ⟶ node y v) (h : node y v ⟶ node x v)
    (eg : g.base = D.original.theory.map f.arrow v)
    (eh : h.base = D.original.theory.map (inv f.arrow) v)
    (ag : ∀ (K : Type u) [CommRing K] [Algebra R K], act f v K = readHom g K)
    (ah : ∀ (K : Type u) [CommRing K] [Algebra R K], act f.symm v K = readHom h K) :
    g ≫ h = 𝟙 _ := by
  apply readHom_ext
  · change g.base ≫ h.base = 𝟙 _
    rw [eg,eh,← D.original.theory.map_comp,IsIso.hom_inv_id,D.original.theory.map_id]
    rfl
  intro K _ _
  rw [readHom_comp, readHom_id, ← ag, ← ah, ← act_trans, Label.trans_symm, act_id]

/-- 比較の両方向の原始保存から、各頂点で元の理論同型の上の同型が得られる。 -/
theorem vertex_iso {t : Terms D} (h : Matches t (underlying x) (underlying y) f)
    (v : D.shape.Vertex) :
    ∃ a : node x v ≅ node y v, a.hom.base = D.original.theory.map f.arrow v ∧
      ∀ (K : Type u) [CommRing K] [Algebra R K], act f v K = readHom a.hom K := by
  obtain ⟨g,eg,ag⟩ := (graph_iff_exists_vertexHom t x y f v).mp (h.1.primitive v)
  obtain ⟨l,el,al⟩ := (graph_iff_exists_vertexHom t y x f.symm v).mp (h.2.primitive v)
  have u := along_inverse (f := f) g l eg el ag al
  have w := along_inverse (f := f.symm) l g el (by
    change g.base = D.original.theory.map (inv (inv f.arrow)) v
    rw [IsIso.inv_inv]; exact eg) al (by rw [symm_symm]; exact ag)
  exact ⟨⟨g,l,u,w⟩,eg,ag⟩


end Intertwining
end SHIGURE.Transport.Constraint
