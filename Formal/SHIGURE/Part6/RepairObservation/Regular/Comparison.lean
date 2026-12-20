import Formal.SHIGURE.Part6.RepairObservation.Regular.Conditions

/-! # Specialization of the complete input system in Setting 21.11

## Implementation notes

Both sides of every three-cell equation are evaluated using the actual
oriented scripts. Their specialization follows from that of the signed
step transports. The homogeneous and constant parts are treated
separately to preserve all equations even on a nonreduced base.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R U I N A J : Type*} [CommRing R] [CommRing U]
  [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
  (D : Data R I N A J K) (B : Layout K) (φ : R →+* U)

/-- Changing the coefficients of the constant comparison sums. -/
theorem map_comparison_zero :
    φ.toAddMonoidHom.compLeft A ∘ tripleMap D.network.M K D.c₀ =
      tripleMap (D.change φ).network.M K (D.change φ).c₀ :=
  map_tripleMap D.network.M K (D.change φ).network.M (φ.toAddMonoidHom.compLeft A)
    (D.map_M φ) D.c₀

/-- The coefficient of each three-cell equation commutes with specialization. -/
theorem map_comparisonMap (v : N → R) :
    φ.toAddMonoidHom.compLeft A ∘ D.network.comparisonMap v =
      (D.change φ).network.comparisonMap (φ.toAddMonoidHom.compLeft N v) := by
  have h := map_tripleMap D.network.M K (D.change φ).network.M (φ.toAddMonoidHom.compLeft A)
    (D.map_M φ) (D.network.C v)
  rw [D.map_C] at h
  exact h

/-- All rows of the linear input map specialize along the same ring map. -/
theorem map_conditions (v : N → R) :
    φ.toAddMonoidHom.compLeft (Rows I A B) (D.conditions B v) =
      (D.change φ).conditions B (φ.toAddMonoidHom.compLeft N v) := by
  funext row
  rcases row with i | (⟨f,a⟩ | ⟨g,a⟩)
  · exact φ.map_mulVec D.known v i
  · exact congrFun (congrFun (D.map_defectMap φ v) f.val) a
  · exact congrFun (congrFun (D.map_comparisonMap φ v) g) a

/-- The targets specialize with the negative signs of the affine terms. -/
theorem map_targets : φ ∘ D.targets B = (D.change φ).targets B := by
  funext row
  rcases row with i | (⟨f,a⟩ | ⟨g,a⟩)
  · rfl
  · exact (map_neg φ _).trans (congrArg Neg.neg
      (congrFun (congrFun (D.map_delta_zero φ) f.val) a))
  · exact (map_neg φ _).trans (congrArg Neg.neg
      (congrFun (congrFun (D.map_comparison_zero φ) g) a))

/-- Valid inputs remain valid through every change of coefficients. -/
theorem valid_map (v : N → R) (h : D.Valid B v) :
    (D.change φ).Valid B (φ.toAddMonoidHom.compLeft N v) := by
  rw [← conditions_iff] at h ⊢
  rw [← D.map_conditions, h]
  exact D.map_targets B φ

end SHIGURE.Ariadne.Regular.Data
