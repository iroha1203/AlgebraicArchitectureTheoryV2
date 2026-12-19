import Formal.SHIGURE.Part5.Diagnostics.CellMapExample
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonLabels
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport

/-!
# 命題16.2　二被覆で退化する比較と恒等比較

## Implementation notes

同じ reading のまま、すべての辺と面が退化する比較を定義16.1 の実例に適用する。係数環に非自明性は不要である。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.CoverExample
variable (Λ : Type*) [CommRing Λ]

/-- 命題16.2 の退化例。頂点は残り、辺と面は零に送られる。 -/
def projection : input.complex Λ ⟶ input.complex Λ :=
  input.comparison input Λ collapseAll id rfl collapse_compatible collapse_maps

/-- 命題16.2 の同じ例の次数 0。定数関数を保つ。 -/
theorem projection_vertex (c : Λ) (a : Label data.value) (i : (input.visible a).V) :
    (projection Λ).f 0 (fun _ _ => c) a i = c :=
  input.comparison_f_zero_apply input Λ collapseAll id rfl collapse_compatible collapse_maps
    (fun _ _ => c) a i

/-- 命題16.2 の同じ例の次数 1。各辺の座標は零になる。 -/
theorem projection_edge (x : Family.C1 input.visible Λ) (a : Label data.value)
    (e : (input.visible a).E) : (projection Λ).f 1 x a e = 0 :=
  input.comparison_f_one_of_none input Λ collapseAll id rfl collapse_compatible collapse_maps
    x a e rfl

/-- 命題16.2 の同じ例の次数 2。各面の座標は零になる。 -/
theorem projection_face (x : Family.C2 input.visible Λ) (a : Label data.value)
    (f : (input.visible a).F) : (projection Λ).f 2 x a f = 0 :=
  input.comparison_f_two_of_none input Λ collapseAll id rfl collapse_compatible collapse_maps
    x a f rfl

/-- 命題16.2 の合成則により退化を繰り返しても同じ比較になる。 -/
theorem projection_idem : projection Λ ≫ projection Λ = projection Λ :=
  (Input.comparison_thenMap input input input Λ collapseAll collapseAll id id
    rfl collapse_compatible collapse_maps rfl collapse_compatible collapse_maps).symm

/-- 命題16.2 の恒等則。二被覆そのものを保つ場合はすべての出現が残る。 -/
theorem input_identity :
    input.comparison input Λ (CellMap.identity diagram.cells) id rfl
      (CellMap.compatible_identity _) maps_input = 𝟙 (input.complex Λ) :=
  input.comparison_identity Λ

end SHIGURE.Diagnostic.CoverExample
