import Formal.SHIGURE.Part5.Diagnostics.Triangle

/-!
# 構成16.2a　面なし三角形の周期と非零類

## Implementation notes

三辺の値を巡回順に加える。実例の頂点差は相殺し、非自明な係数環では一辺だけ値 1 の閉元は零類にならない。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.Triangle

variable (Λ : Type*) [CommRing Λ]

/-- 構成16.2a の一次の座標は唯一のラベルの辺関数。 -/
abbrev Edges := Family.C1 input.visible Λ

/-- 構成16.2a の周期。 -/
def period : Edges Λ →ₗ[Λ] Λ where
  toFun z := z label (edge label 0) + z label (edge label 1) + z label (edge label 2)
  map_add' x y := by simp only [Pi.add_apply]; abel
  map_smul' r x := by simp only [Pi.smul_apply, smul_add, RingHom.id_apply]

/-- 構成16.2a の三辺の周期の値。 -/
theorem period_apply (z : Edges Λ) : period Λ z =
    z label (edge label 0) + z label (edge label 1) + z label (edge label 2) := rfl

/-- 構成16.2a の全ての頂点差は周期が零になる。 -/
theorem period_d (x : Family.C0 input.visible Λ) :
    period Λ ((input.complex Λ).d 0 1 x) = 0 := by
  rw [period_apply, Input.d_zero, Input.d_zero, Input.d_zero]
  change x label (vertex label 1) - x label (vertex label 0) +
    (x label (vertex label 2) - x label (vertex label 1)) +
    (x label (vertex label 0) - x label (vertex label 2)) = 0
  abel

/-- 構成16.2a の面なし三角形では全ての辺関数が閉元を定める。 -/
def closed (z : Edges Λ) : LinearMap.ker ((input.complex Λ).d 1 (1+1)).hom :=
  ⟨z, by
    change (input.complex Λ).d 1 2 z = 0
    funext a f
    exact Empty.elim f.val⟩

/-- 構成16.2a の周期を指定する最初の辺の座標。 -/
def first (t : Λ) : Edges Λ := fun _ e =>
  if (show Fin 3 from e.val) = 0 then t else 0

/-- 構成16.2a の周期は任意の値を取る。 -/
theorem period_first (t : Λ) : period Λ (first Λ t) = t := by
  change t + 0 + 0 = t
  rw [add_zero, add_zero]

/-- 構成16.2a の閉元が零類を表すならば周期は零になる。 -/
theorem class_first_eq_zero_iff (t : Λ) :
    classOf (input.complex Λ) 1 (closed Λ (first Λ t)) = 0 ↔ t = 0 := by
  rw [classOf_eq_zero_iff]
  constructor
  · rintro ⟨x,hx⟩
    rw [← period_first Λ t]
    exact (congrArg (period Λ) hx.symm).trans (period_d Λ x)
  · rintro rfl
    refine ⟨0, ?_⟩
    rw [map_zero]
    change (0 : Edges Λ) = first Λ 0
    funext a e
    simp [first]

end SHIGURE.Diagnostic.Triangle
