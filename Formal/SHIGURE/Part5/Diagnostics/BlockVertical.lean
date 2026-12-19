import Formal.SHIGURE.Part5.Diagnostics.BlockMatrix

/-!
# 定理16.6　原始微分の垂直面の列

## Implementation notes

構成16.5 の `vertical_iff` で三辺を垂直辺として取り出し、`joinEdge` で元の
原始微分と照合する。これにより同じ辺の複数の出現を保ち、水平成分の消滅も
列の定義に組み込まずに証明できる。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

include hm

/-- 定理16.6 の `colV` の基底公式。命題16.2 の整合性から構成16.5 の垂直面の
三辺が退化し、定義16.1 の交代和が垂直成分だけに現れる。 -/
theorem colV_single (f : VerticalFace m) :
    colV m (single f 1) =
      (single ⟨K.e01 f.val, ((vertical_iff m hm _).mp f.property).1⟩ 1 -
       single ⟨K.e02 f.val, f.property.2⟩ 1 +
       single ⟨K.e12 f.val, ((vertical_iff m hm _).mp f.property).2.2⟩ 1, 0) := by
  apply (joinEdge m).injective
  rw [colV_apply, join_upper, joinFace_v, Cells.boundary2_single,
    ← LinearMap.inl_apply (R := ℚ), map_add, map_sub]
  simp only [LinearMap.inl_apply, map_add, map_sub, joinEdge_v]

/-- 定理16.6 の `V` の基底公式。命題16.2 の整合性で得た垂直辺の交代和を
構成16.5 の粗頂点上の微分との比較に使う。 -/
theorem V_single (f : VerticalFace m) :
    V m (single f 1) =
      single ⟨K.e01 f.val, ((vertical_iff m hm _).mp f.property).1⟩ 1 -
      single ⟨K.e02 f.val, f.property.2⟩ 1 +
      single ⟨K.e12 f.val, ((vertical_iff m hm _).mp f.property).2.2⟩ 1 := by
  rw [V_apply, colV_single m hm]

/-- 定理16.6 のブロック表示の第1列。命題16.2 の整合性のもとで
構成16.5 の垂直面の任意の有理線形結合に対し、水平成分が消える。 -/
theorem colV_eq (x : Fv m) : colV m x = (V m x, 0) := by
  have h : colV m = (LinearMap.inl ℚ (Ev m) (Eh m)).comp (V m) := by
    apply (llift (Ev m × Eh m) ℚ ℚ (VerticalFace m)).symm.injective
    funext f
    rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply,
      colV_single m hm, V_single m hm, LinearMap.inl_apply]
  exact LinearMap.congr_fun h x

end SHIGURE.Diagnostic.Image
