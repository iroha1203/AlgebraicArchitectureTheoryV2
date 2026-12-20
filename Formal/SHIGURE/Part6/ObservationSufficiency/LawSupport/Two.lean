import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Vertices
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.ZeroDegree

/-!
# 定理20.14　道側の第一領域での零次の二座標

## Implementation notes

辺 b₋₁ の両端が一成分、孤立点 w₀ がもう一成分である。各成分の代表での
評価を用いると、比較の像が二座標の対角線であることも直接読める。
-/

namespace SHIGURE.LawSupport.Cycle

universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 道側の第一領域で v₀ と w₀ を読む線形写像。 -/
def pathRead : LinearMap.ker ((fine false (leftSet k)).d0 Λ) →ₗ[Λ] Λ × Λ where
  toFun x := (x.val (center k false), x.val (current k false))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 道側の閉元は v₀ と w₀ の値で決まる。 -/
theorem pathRead_injective : Function.Injective (pathRead k Λ) := by
  intro x y h
  have hv : x.val (center k false) = y.val (center k false) := congrArg Prod.fst h
  apply Subtype.ext
  funext p
  rcases left_vertices k false p with rfl | rfl | rfl
  · exact hv
  · exact (center_previous x.val x.property).symm.trans
      (hv.trans (center_previous y.val y.property))
  · exact congrArg Prod.snd h

/-- 道側では a₀ が無いため w₀ の値は他の二頂点と独立に指定できる。 -/
theorem pathRead_surjective : Function.Surjective (pathRead k Λ) := by
  rintro ⟨c, d⟩
  let y (p : C k × Bool) := if p = w 0 then d else c
  let x (p : (fine false (leftSet k)).V) := y p.val
  have hx : (fine false (leftSet k)).d0 Λ x = 0 := by
    funext e
    rcases visible_cases e with ⟨i, hi, he, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ((he.resolve_left (by decide)) hi).elim
    · have h : i = -1 := eq_neg_of_add_eq_zero_left hi
      subst i
      rw [d_b, Pi.zero_apply]
      change (if v (-1 + 1 : C k) = w 0 then d else c) -
        (if w (-1 : C k) = w 0 then d else c) = 0
      simp [v, w]
  refine ⟨⟨x, hx⟩, ?_⟩
  change ((if v (0 : C k) = w 0 then d else c), if w (0 : C k) = w 0 then d else c) = _
  simp [v, w]

/-- 定理20.14 の道側、特に k = 0 で n = 2 の場合に H⁰ が二次元。 -/
def pathZero :
    ((fine false (leftSet k)).cochains Λ).homology 0 ≃ₗ[Λ] Λ × Λ :=
  (vertexClass _ Λ).symm.trans (LinearEquiv.ofBijective (pathRead k Λ)
    ⟨pathRead_injective k Λ, pathRead_surjective k Λ⟩)

/-- 定理20.14 の閉路側、特に k = 0 で n = 2 の場合に H⁰ が一次元。 -/
def cycleZero : Λ ≃ₗ[Λ] ((fine true (leftSet k)).cochains Λ).homology 0 :=
  connectedClass _ Λ (center k true) left_connected

end
end SHIGURE.LawSupport.Cycle
