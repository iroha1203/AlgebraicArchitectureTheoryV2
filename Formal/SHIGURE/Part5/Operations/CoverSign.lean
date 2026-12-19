import Formal.SHIGURE.Part5.Operations.CoverDelta
import Formal.SHIGURE.Part5.Operations.ReadClass
import Formal.SHIGURE.Part5.Operations.ActualClass

/-!
# 構成16.12 と定理12.5 の符号反転同型

## Implementation notes

構成16.12 の複体は整数次数の加群、定理12.5 の複体は自然数次数の可換群である。
両複体を同じ圏に移すと次数と係数の変更も追う必要がある。そこで頂点・辺の座標で
符号反転が微分と可換することを示し、`sameQuotient` で元の一次類を直接比較する。
辺の向きと頂点順のずれは `edgesEquiv` が扱う。ここでの符号反転は両章の差の規約に由来する。
-/

open SHIGURE.Cech
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} (K : Cells.{z}) (R : L × S → L × S → Prop)
  [LinearOrder K.V] (h : Simple K)

/-- 構成16.12 の単純グラフで、頂点と辺の符号反転は定理12.5 の微分と可換する。
頂点の全順序は順序付き交差の表示に使い、`delta_vertex` が辺の向きを処理する。 -/
theorem delta_vertex_neg (p : K.V → Moves R) :
    delta (starCoeff K (Moves R)) 0 ((vertexEquiv K (Moves R)).symm (-p)) =
      edgesEquiv K (Moves R) h (-(diff K R p)) := by
  rw [delta_vertex K R h, map_neg (diff K R)]

/-- 構成16.12 の辺値を定理12.5 の符号で一次類に送る `signEquiv` 用の写像。
単純性で辺座標を同定し、三重交差の空性から `delta_one_eq_zero` で閉性を得る。 -/
def signedClass : (K.E → Moves R) →ₗ[ℤ] Cech.H (starCoeff K (Moves R)) 1 :=
  let e := (AddEquiv.neg _).trans (edgesEquiv K (Moves R) h)
  ((Cech.classOf (starCoeff K (Moves R)) 1).comp
    (e.toAddMonoidHom.codRestrict _ fun _ => delta_one_eq_zero K (Moves R) _)).toIntLinearMap

/-- 構成16.12 の単純グラフ上で `signedClass` を定理12.5 の閉元で計算する式。 -/
theorem signedClass_apply (g : K.E → Moves R) :
    signedClass K R h g = Cech.classOf (starCoeff K (Moves R)) 1
      ⟨edgesEquiv K (Moves R) h (-g), delta_one_eq_zero K (Moves R) _⟩ := rfl

/-- 構成16.12 の単純性による辺座標の全射性と定理12.5 の代表元の存在から、
`signedClass` は全ての一次類を与える。 -/
theorem signedClass_surjective : Function.Surjective (signedClass K R h) := by
  intro c
  obtain ⟨x, rfl⟩ := Cech.classOf_surjective _ 1 c
  obtain ⟨g, hg⟩ := (edgesEquiv K (Moves R) h).surjective x.val
  refine ⟨-g, ?_⟩
  rw [signedClass_apply, neg_neg]
  exact congrArg (Cech.classOf _ 1) (Subtype.ext hg)

/-- 構成16.12 の単純グラフに対する `signEquiv` の核の比較。
頂点補正を符号反転すると定理12.5 の零次微分の像を与え、頂点座標の全射性から逆も従う。 -/
theorem toEdgeClass_zero_iff_signedClass (g : K.E → Moves R) :
    toEdgeClass K R g = 0 ↔ signedClass K R h g = 0 := by
  rw [toEdgeClass_apply, edgeClass_zero_iff, signedClass_apply, Cech.classOf_zero _ (n := 0),
    ((AddEquiv.neg _).trans (vertexEquiv K (Moves R)).symm).surjective.exists]
  apply exists_congr
  intro p
  change _ ↔ delta _ 0 ((vertexEquiv K (Moves R)).symm (-p)) = edgesEquiv K (Moves R) h (-g)
  rw [delta_vertex_neg K R h, (edgesEquiv K (Moves R) h).injective.eq_iff, neg_inj]

/-- 構成16.12 と定理12.5 の符号反転が誘導する一次コホモロジーの同型。
§16.5 の単純性と順序付き被覆の頂点順を使い、ラベル保存は必要としない。 -/
def signEquiv : (actual K R).homology 1 ≃ₗ[ℤ] Cech.H (starCoeff K (Moves R)) 1 :=
  sameQuotient (toEdgeClass K R) (signedClass K R h) (toEdgeClass_surjective K R)
    (signedClass_surjective K R h) (toEdgeClass_zero_iff_signedClass K R h)

/-- 構成16.12 の単純グラフで、`signEquiv` は任意の辺値の類を
定理12.5 の符号規約に従う反対符号の代表の類へ送る。 -/
theorem signEquiv_apply (g : K.E → Moves R) :
    signEquiv K R h (edgeClass K R g) = Cech.classOf (starCoeff K (Moves R)) 1
      ⟨edgesEquiv K (Moves R) h (-g), delta_one_eq_zero K (Moves R) _⟩ :=
  sameQuotient_apply (toEdgeClass K R) (signedClass K R h) (toEdgeClass_surjective K R)
    (signedClass_surjective K R h) (toEdgeClass_zero_iff_signedClass K R h) g

end SHIGURE.Diagnostic.Operation
