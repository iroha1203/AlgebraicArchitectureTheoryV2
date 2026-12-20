import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.TrianglePeriod
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Invariant

/-!
# 例20.10　回転による安全な併合の巡回

## Implementation notes

原始有向辺を保存する回転から輸送を計算する。分割三つの別個の行列計算を行うと、
原始入力の同型が比較を保つという構成20.8 の結論と結び付かない。
-/

namespace SHIGURE.Coarsening.Triangle

/-- 例20.10 の回転は三つの原始条件を満たす。 -/
def rotate : cycle.Iso cycle where
  s := Equiv.refl _
  t := Equiv.refl _
  v := rotation
  read _ := rfl
  edge _ _ := rotation.injective.eq_iff.symm
  support _ _ := Iff.rfl

/-- 例20.10 の回転は単独で残る頂点を次の頂点に移す。 -/
theorem rotate_merge (i : Fin 3) : rotate.transport (merge i) = merge (rotation i) := by
  apply Prod.ext
  · rfl
  · apply Partition.ext
    intro x y
    change (decide (rotation.symm x = i) = decide (rotation.symm y = i)) ↔
      (decide (x = rotation i) = decide (y = rotation i))
    simp only [Equiv.symm_apply_eq]

/-- 例20.10 の三併合に対する巡回置換を明記する。 -/
theorem cycle_merges :
    rotate.transport (merge 0) = merge 1 ∧ rotate.transport (merge 1) = merge 2 ∧
    rotate.transport (merge 2) = merge 0 :=
  ⟨rotate_merge 0, rotate_merge 1, rotate_merge 2⟩

/-- 例20.10 のすべての二頂点併合の安全性。 -/
theorem merge_safe (i : Fin 3) : cycle.Safe (merge i) := by
  have h₀ : cycle.Safe (merge 0) := cycle_merges.2.2 ▸ rotate.safe_transport _ merge_two_safe
  have h₁ : cycle.Safe (merge 1) := cycle_merges.1 ▸ rotate.safe_transport _ h₀
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact merge_two_safe

/-- 例20.10 のすべての併合後の H¹ は、比較と巡回和の合成で有理数体と同型。 -/
noncomputable def mergePeriod (i : Fin 3) :
    (cycle.quotient (merge i)).H1 Set.univ ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.ofBijective _ (merge_safe i Set.univ)).trans finePeriod

/-- 例20.10 の同型は各併合で縮約を含む辺の像の巡回和を保存する。 -/
theorem merge_period (i : Fin 3) (z : ((cycle.quotient (merge i)).graph Set.univ).E → ℚ) :
    let w := pullEdge (cycle.visibleMap (merge i) Set.univ) z
    mergePeriod i (classOf _ z) = w (side 0) + w (side 1) + w (side 2) := rfl

/-- 例20.10 の二頂点併合の商の剰余類を判定する。 -/
theorem merge_proj (i x y : Fin 3) :
    (merge i).2.proj x = (merge i).2.proj y ↔ (x = i ↔ y = i) := by
  rw [Partition.proj_eq]
  change decide (x = i) = decide (y = i) ↔ _
  simp

/-- 例20.10 の各商では二つの商頂点が残り、辺はその間の両方向に一本ずつ。 -/
theorem merge_graph (i : Fin 3) :
    let q := (merge i).2.proj
    let N := cycle.quotient (merge i)
    q i ≠ q (rotation i) ∧ (∀ v : N.V, v = q i ∨ v = q (rotation i)) ∧
      (∀ x y : N.V, N.edge x y ↔ x ≠ y) := by
  let q := (merge i).2.proj
  let N := cycle.quotient (merge i)
  have hn : ∀ j : Fin 3, rotation j ≠ j := by decide
  have hn' : ∀ j : Fin 3, rotation (rotation j) ≠ j := by decide
  have hne : q i ≠ q (rotation i) := fun e => hn i ((merge_proj _ _ _).mp e |>.mp rfl)
  have hv (v : N.V) : v = q i ∨ v = q (rotation i) := by
    obtain ⟨x, rfl⟩ := (merge i).2.surjective v
    by_cases h : x = i
    · exact Or.inl (congrArg q h)
    · exact Or.inr ((merge_proj _ _ _).mpr (iff_of_false h (hn i)))
  refine ⟨hne, hv, fun x y => ⟨fun e => e.1, fun h => ?_⟩⟩
  rcases hv x with rfl | rfl <;> rcases hv y with rfl | rfl
  · exact (h rfl).elim
  · exact ⟨h, i, rotation i, rfl, rfl, rfl⟩
  · have hr : ∀ j : Fin 3, rotation (rotation (rotation j)) = j := by decide
    exact ⟨h, rotation (rotation i), i, hr i,
      (merge_proj _ _ _).mpr (iff_of_false (hn' i) (hn i)), rfl⟩
  · exact (h rfl).elim

/-- 例20.10 の異なる二つの併合は互いに細分ではない。 -/
theorem merge_le_iff (i j : Fin 3) : merge i ≤ merge j ↔ i = j := by
  constructor
  · intro h
    by_contra hne
    have hk : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
    obtain ⟨k, hki, hkj⟩ := hk i j hne
    have he := (merge_proj i j k).mpr (iff_of_false (Ne.symm hne) hki)
    have he' := (cycle.le_iff.mp h).2 j k (Partition.proj_eq.mp he)
    exact hkj (((merge_proj j j k).mp (Partition.proj_eq.mpr he')).mp rfl)
  · rintro rfl
    exact le_rfl

/-- 例20.10 の三つの併合は相異なる。 -/
theorem merge_injective : Function.Injective merge :=
  fun i j h => (merge_le_iff i j).mp (le_of_eq h)

/-- 回転はどの二頂点併合も固定しない。 -/
theorem rotate_moves (i : Fin 3) : rotate.transport (merge i) ≠ merge i := by
  rw [rotate_merge]
  exact fun h => cycle.noLoop i (merge_injective h)

end SHIGURE.Coarsening.Triangle
