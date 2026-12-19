import Formal.SHIGURE.Part5.Diagnostics.GlobalParallel

/-!
# 定理16.25　和集合で現れる平行辺の一次コホモロジー類

## Implementation notes

大域比較の終域で非零類を直接与えるため、次元計算を経ずに定義16.1 の辺関数を使う。
面がないので全ての辺関数が閉じている。頂点関数の微分は平行辺上で同じ値を取るため、
二辺にそれぞれ 0 と 1 を与えると、その類は消えない。
-/

namespace SHIGURE.Diagnostic.Gluing.ParallelExample

/-- 定理16.25 の大域比較の反例用補題。体には ℚ を取り、面の不在と端点の一致は
`graph Bool`、二辺の可視性は `fine_union_edge` から従う。 -/
theorem fine_union_nontrivial :
    Nontrivial (((fine.part ({false} ∪ {true})).complex ℚ).homology 1) := by
  let K := (fine.part ({false} ∪ {true})).cells
  let z : Family.C1 K ℚ := fun _ e => cond e.val 1 0
  have hz : z ∈ LinearMap.ker ((Family.complex K ℚ).d 1 (1 + 1)).hom := by
    change ((Family.complex K ℚ).d 1 2).hom z = 0
    rw [Family.complex_d_one]
    funext i f
    exact Empty.elim f.val
  refine ⟨⟨classOf (Family.complex K ℚ) 1 ⟨z, hz⟩, 0, ?_⟩⟩
  intro h
  have hmem := (classOf_eq_zero_iff _ _ _).mp h
  change z ∈ LinearMap.range ((Family.complex K ℚ).d 0 1).hom at hmem
  rw [Family.complex_d_zero] at hmem
  obtain ⟨x, hx⟩ := hmem
  change Family.d0 K ℚ x = z at hx
  have he : Family.d0 K ℚ x () (fine_union_edge false) =
      Family.d0 K ℚ x () (fine_union_edge true) := by
    rw [Family.d0_apply, Cells.d0_apply, Cells.d0_apply]
    rfl
  rw [hx] at he
  exact zero_ne_one (show (0 : ℚ) = 1 from he)

end SHIGURE.Diagnostic.Gluing.ParallelExample
