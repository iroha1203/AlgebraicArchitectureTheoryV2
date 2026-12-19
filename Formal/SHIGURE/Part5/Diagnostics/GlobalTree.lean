import Formal.SHIGURE.Part5.Diagnostics.GlobalParallel
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 定理16.25　平行辺の比較における局所同型

## Implementation notes

定義16.1 の可視辺が高々一本なら、始点に零、終点に辺の値を置けば原始元を得る。
辺の存在を仮定すると空領域に適用できないため、辺がない場合は零関数を使う。
単一ラベルの複体から `unitIso` でセル複体へ移り、この計算を命題16.2 の
比較が作用する実際の一次コホモロジーに戻す。
-/

open CategoryTheory HomologicalComplex

noncomputable section
namespace SHIGURE.Diagnostic.Gluing.ParallelExample

/-- 定理16.25 の例の計算補題。定義16.1 の可視辺の一意性は粗側では
辺の型が `Unit` であること、細側では `fine_local_edge` で保証する。 -/
private theorem subsingleton_one {E T : Type} [Finite E] (P : Area (graph E) T Unit)
    (h : Subsingleton (P.cells ()).E) : Subsingleton ((P.complex ℚ).homology 1) := by
  let H := homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 1
  let e := (H.mapIso (P.unitIso ℚ)).toLinearEquiv
  apply subsingleton_of_forall_eq 0
  intro x
  apply e.injective
  rw [map_zero]
  obtain ⟨z, hz⟩ := classOf_surjective ((P.cells ()).cochains ℚ) 1 (e x)
  rw [← hz, classOf_eq_zero_iff]
  change z.val ∈ LinearMap.range (((P.cells ()).cochains ℚ).d 0 1).hom
  rw [Cells.cochains_d_zero]
  let y : (P.cells ()).E → ℚ := z.val
  rcases isEmpty_or_nonempty (P.cells ()).E with he | hn
  · exact ⟨0, funext (fun b => (he.false b).elim)⟩
  · obtain ⟨a⟩ := hn
    let v : (P.cells ()).V → ℚ := fun i => cond i.val (y a) 0
    refine ⟨v, ?_⟩
    change (P.cells ()).d0 ℚ v = y
    funext b
    rw [Cells.d0_apply, h.elim b a]
    exact sub_zero (y a)

/-- 定理16.25 の例の粗側の一次消滅。定義16.1 の可視辺は任意の領域で
元の一本の部分型であり、和集合に対してもこの計算を使える。 -/
theorem coarse_subsingleton (A : Set Bool) :
    Subsingleton (((coarse.part A).complex ℚ).homology 1) := by
  apply subsingleton_one
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim (α := Unit) a.val b.val)⟩

/-- 定理16.25 の局所比較の細側。各一点領域で見える辺は
`fine_local_edge` によりその点を添字とする辺に限られる。 -/
theorem fine_local_subsingleton (b : Bool) :
    Subsingleton (((fine.part {b}).complex ℚ).homology 1) := by
  apply subsingleton_one
  exact ⟨fun a c => Subtype.ext ((fine_local_edge b a).trans (fine_local_edge b c).symm)⟩

/-- 定理16.25 の局所同型の仮定を両方の一点領域で満たす。
命題16.2 の比較条件は `fold_compatible`、`fold_maps`、`fold_values` から得る。 -/
theorem local_bijective (b : Bool) :
    Function.Bijective (fine.comparisonOne coarse ℚ fold id fold_compatible fold_maps
      fold_values {b}) :=
  ⟨fun x y _ => (coarse_subsingleton {b}).elim x y,
    fun y => ⟨0, (fine_local_subsingleton b).elim _ y⟩⟩

/-- 定理16.25 の例の交差でも粗側で見える辺は高々一本。 -/
theorem coarse_meet_subsingleton (A B : Set Bool) :
    Subsingleton (((coarse.meet A B).complex ℚ).homology 1) := by
  apply subsingleton_one
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim (α := Unit) a.val b.val)⟩

end SHIGURE.Diagnostic.Gluing.ParallelExample
