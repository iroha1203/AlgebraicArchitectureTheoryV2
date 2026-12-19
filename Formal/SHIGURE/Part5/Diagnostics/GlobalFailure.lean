import Formal.SHIGURE.Part5.Diagnostics.GlobalCycle
import Formal.SHIGURE.Part5.Diagnostics.GlobalTree

/-!
# 定理16.25　局所同型が大域同型に延びない実例

## Implementation notes

実セル比較で局所同型から大域の全射性が従わないことを確認する。交差で消える像が零なので、失敗の原因を零次差制限の余核の比較に特定できる。
-/

namespace SHIGURE.Diagnostic.Gluing
namespace ParallelExample

/-- 定理16.25 の反例で粗側の一次は和集合でも零、細側は平行辺の類を持つ。 -/
theorem union_not_surjective :
    ¬ Function.Surjective (fine.comparisonOne coarse ℚ fold id fold_compatible fold_maps fold_values ({false} ∪ {true})) := by
  intro h
  haveI := coarse_subsingleton ({false} ∪ {true})
  haveI := h.subsingleton
  exact not_nontrivial_iff_subsingleton.mpr this fine_union_nontrivial

/-- 定理16.25 の反例で Z は零。交差の粗側の一次消滅を使う。 -/
theorem lost_trivial : fine.lostSpace coarse ℚ fold id fold_compatible fold_maps fold_values {false} {true} = ⊥ := by
  exact Submodule.subsingleton_iff_eq_bot.mp
    ⟨fun _ _ => Subtype.ext ((coarse_meet_subsingleton {false} {true}).elim _ _)⟩

/-- 定理16.25 の反例で q は全射でない。粗側の j の単射性により q の始域は零。 -/
theorem q_not_surjective : ¬ Function.Surjective (fine.qMap coarse ℚ fold id fold_compatible fold_maps fold_values {false} {true}) := by
  intro h
  have hi : Function.Injective (fine.qMap coarse ℚ fold id fold_compatible fold_maps fold_values {false} {true}) := fun _ _ _ =>
    coarse.j_injective ℚ {false} {true} ((coarse_subsingleton _).elim _ _)
  exact union_not_surjective ((fine.global_iff coarse ℚ fold id fold_compatible fold_maps fold_values {false} {true} (local_bijective false) (local_bijective true)).mpr ⟨⟨hi,h⟩,lost_trivial⟩).2

/-- 定理16.25 の判定を局所同型である平行辺の比較に適用する。 -/
theorem union_not_bijective :
    ¬ Function.Bijective (fine.comparisonOne coarse ℚ fold id fold_compatible fold_maps fold_values ({false} ∪ {true})) :=
  fun h => q_not_surjective ((fine.global_iff coarse ℚ fold id fold_compatible fold_maps fold_values {false} {true} (local_bijective false) (local_bijective true)).mp h).1.2

end ParallelExample

end SHIGURE.Diagnostic.Gluing
