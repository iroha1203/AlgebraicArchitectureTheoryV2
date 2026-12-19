import Formal.SHIGURE.Part5.Diagnostics.BlockMatrix

/-!
# 定理16.6　水平面の列と三辺の交代和

## Implementation notes

構成16.5 の水平面について、命題16.2 の面の条件から各辺が水平であることを得る。
三辺の像を集合にまとめると辺の重複による相殺を失うため、細側の各出現を保ったまま
`joinEdge` で定義16.1 の微分と比較する。最後に自由加群の基底から全ての列へ延長する。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

include hm

/-- 構成16.5 の `HorizontalFace` の補題。命題16.2 の面の条件を、
水平面の像である粗面に適用して三つの水平辺を得る。 -/
theorem horizontal_sides (f : HorizontalFace m) :
    (m.e (K.e01 f.val)).isSome ∧ (m.e (K.e02 f.val)).isSome ∧ (m.e (K.e12 f.val)).isSome := by
  obtain ⟨b, h⟩ := Option.isSome_iff_exists.mp f.property
  obtain ⟨h01, h02, h12⟩ := hm.face f.val b h
  rw [h01, h02, h12]
  exact ⟨rfl, rfl, rfl⟩

/-- 定理16.6 の `colH` の基底公式。命題16.2 の面の条件で得た水平辺のみで
定義16.1 の三辺の交代和を復元できるため、垂直成分は零である。 -/
theorem colH_single (f : HorizontalFace m) :
    colH m (single f 1) =
      (0, single ⟨K.e01 f.val, (horizontal_sides m hm f).1⟩ 1 -
        single ⟨K.e02 f.val, (horizontal_sides m hm f).2.1⟩ 1 +
        single ⟨K.e12 f.val, (horizontal_sides m hm f).2.2⟩ 1) := by
  apply (joinEdge m).injective
  rw [colH_apply, join_upper, joinFace_h, Cells.boundary2_single,
    ← LinearMap.inr_apply (R := ℚ), map_add, map_sub, map_add, map_sub]
  simp only [LinearMap.inr_apply, joinEdge_h]

/-- 定理16.6 の `H` の基底公式。命題16.2 の面の条件の下、構成16.5 の
水平面から水平辺への微分を各出現の符号つきで計算する。 -/
theorem H_single (f : HorizontalFace m) :
    H m (single f 1) =
      single ⟨K.e01 f.val, (horizontal_sides m hm f).1⟩ 1 -
        single ⟨K.e02 f.val, (horizontal_sides m hm f).2.1⟩ 1 +
        single ⟨K.e12 f.val, (horizontal_sides m hm f).2.2⟩ 1 := by
  rw [H_apply, colH_single m hm]

/-- 定理16.6 の ∂₂ の第三列。命題16.2 の整合性を満たす比較に対し、
構成16.5 の水平面の任意の有理線形結合から垂直辺への成分は零である。 -/
theorem colH_eq (x : Fh m) : colH m x = (0, H m x) := by
  have h : colH m = (LinearMap.inr ℚ (Ev m) (Eh m)).comp (H m) := by
    apply (Finsupp.llift (Ev m × Eh m) ℚ ℚ (HorizontalFace m)).symm.injective
    funext f
    rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply, LinearMap.inr_apply,
      colH_single m hm, H_single m hm]
  exact LinearMap.congr_fun h x

end SHIGURE.Diagnostic.Image
