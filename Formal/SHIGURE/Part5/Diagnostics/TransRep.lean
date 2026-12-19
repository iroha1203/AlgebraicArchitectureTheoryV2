import Formal.SHIGURE.Part5.Diagnostics.TransBase

/-!
# 定理16.6　適合空間の垂直代表

## Implementation notes

§16.3 の連結射を任意の代表から計算できるように、代表を選ぶ切断は固定しない。
退化部分の閉コチェインを垂直辺に制限して代表の存在を示す。
代表の差は垂直サイクルを零化するので、双対射の像の記述から頂点コチェインを取り出せる。
-/

open Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 証明第3段階の `Represents` の存在補題。命題16.2 の整合条件の下で、
適合空間の任意の元を第2段階の同型で退化部分の一次コホモロジーに戻す。 -/
theorem exists_representative (r : R m hm) : ∃ z, Represents m hm r z := by
  obtain ⟨q, hq⟩ := classOf_surjective (Q m hm) 1 ((relationEquiv m hm).symm r)
  let p : LinearMap.ker (l₂ m).dualMap := q
  refine ⟨p.val.comp (LinearMap.inl ℚ _ _), ?_, ?_⟩
  · intro x
    have e : l₂ m (x, 0) = (V m x, 0) := by
      rw [Prod.ext_iff, Subtype.ext_iff, l₂_fst, l₂_snd]
      change V m x + D m 0 = V m x ∧ B m 0 = 0
      rw [map_zero, add_zero, map_zero]
      exact ⟨rfl, rfl⟩
    change p.val (V m x, 0) = 0
    rw [← e]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp p.property) (x, 0)
  · have e : relationEquiv m hm (classOf (Q m hm) 1 p) = r :=
      (relationEquiv m hm).apply_eq_iff_eq_symm_apply.mpr hq
    rw [← e]
    exact relationEquiv_class m hm p

/-- 定理16.6 証明第3段階の `Represents` の交換補題。命題16.2 の整合条件から
`AV = 0` を得る。出発点の代表 `h` は `exists_representative` で取れる。 -/
theorem represents_iff_shift (r : R m hm) (z z' : Dual ℚ (Ev m)) (h : Represents m hm r z) :
    Represents m hm r z' ↔ ∃ γ : Dual ℚ (Chains K.V), z' = z + γ.comp (A m) := by
  constructor
  · intro h'
    have e : z' - z ∈ LinearMap.range (A m).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro v hv
      exact sub_eq_zero.mpr ((h'.2 ⟨v, hv⟩).symm.trans (h.2 ⟨v, hv⟩))
    obtain ⟨γ, hγ⟩ := e
    refine ⟨γ, ?_⟩
    change γ.comp (A m) = z' - z at hγ
    rw [hγ, add_sub_cancel]
  · rintro ⟨γ, rfl⟩
    constructor
    · intro x
      rw [LinearMap.add_apply, LinearMap.comp_apply, AV m hm, map_zero, add_zero, h.1]
    · intro v
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mem_ker.mp v.property,
        map_zero, add_zero, h.2]

end SHIGURE.Diagnostic.Image
