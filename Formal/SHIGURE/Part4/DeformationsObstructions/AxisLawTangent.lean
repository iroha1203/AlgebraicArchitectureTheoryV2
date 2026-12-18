import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawLine

/-! # The actual tangent map in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open FirstOrder FirstOrder.Axes Jet
open scoped Polynomial
variable (k : Type u) [Field k]

/-- At the node the two coordinates are free, since the whole row vanishes. -/
def allDirections : (Fin 2 → k) ≃ₗ[k] Directions ![0,0] (law k) where
  toFun v := ⟨v,(direction k 0 v).mpr (zero_mul _)⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinates on the entire deformation fiber at the original origin. -/
def plane : (Fin 2 → k) ≃ Deformations ![0,0] (equations k) (on_axis k 0) :=
  (allDirections k).toEquiv.trans (deformations k 0)

/-- Read a deformation coordinate on the original variables. -/
theorem plane_apply (v : Fin 2 → k) (i : Fin 2) :
    (plane k v).val (coordinate k i) = jet 0 (v i) := by
  have h := realize_X ![0,0] (equations k) (law k) (on_axis k 0) rfl
    (allDirections k v) i
  have e : (![0,0] : Fin 2 → k) i = 0 := by fin_cases i <;> rfl
  rw [e] at h
  exact h

/-- The horizontal inclusion is linear over the ground field. -/
def horizontal : k →ₗ[k] (Fin 2 → k) where
  toFun u := ![u,0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' a x := by ext i; fin_cases i <;> simp

/-- In coordinates the induced direction has zero vertical component. -/
theorem horizontal_apply (u : k) : horizontal k u = ![u,0] := rfl

/-- The comparison by precomposition induces the displayed linear map. -/
theorem comparison (u : k) : compare k (line k u) = plane k (horizontal k u) := by
  apply Subtype.ext
  apply ext
  intro i
  rw [plane_apply]
  change (along k u).val (impose k (coordinate k i)) = _
  fin_cases i
  · exact (congrArg (along k u).val (first k)).trans (along_X k u)
  · exact (congrArg (along k u).val (second k)).trans ((map_zero _).trans
      ((jet_zero 0 0).mpr ⟨rfl,rfl⟩).symm)

/-- This map misses the vertical direction. -/
theorem missing : ¬ Function.Surjective (horizontal k) := by
  intro h
  obtain ⟨_,e⟩ := h ![0,1]
  exact zero_ne_one (congrFun e 1)

end SHIGURE.AxisLaw
