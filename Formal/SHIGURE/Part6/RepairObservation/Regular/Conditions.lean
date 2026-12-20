import Formal.SHIGURE.Part6.RepairObservation.Regular.Translation

/-! # The full input equations of Setting 21.11

## Implementation notes

The known equations, fixed laws and comparisons are stacked in that
order. Each affine condition has its own constant on the right. In
particular the ambient origin need not satisfy the fixed laws or any
three-cell equation. This also covers inconsistent input systems.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R I N A J : Type*} [CommRing R] [Fintype A] [DecidableEq A] [Fintype N]
  (D : Data R I N A J K) (B : Layout K)

/-- All primitive input conditions evaluated at the specified input. -/
def Valid (v : N → R) : Prop :=
  D.known *ᵥ v = D.value ∧
  (∀ f ∈ B.P.faces, D.network.delta v f = 0) ∧
  tripleMap D.network.M K (D.network.comparisons v) = 0

/-- Linear part of the input equations before writing their matrix. -/
def conditions : (N → R) →ₗ[R] (Rows I A B → R) :=
  LinearMap.pi (Sum.elim
    (fun i => (LinearMap.proj i).comp D.known.mulVecLin)
    (Sum.elim
      (fun p => (LinearMap.proj p.2).comp
        ((LinearMap.proj p.1.val).comp D.network.defectMap))
      (fun p => (LinearMap.proj p.2).comp
        ((LinearMap.proj p.1).comp D.network.comparisonMap))))

/-- The imposed values and the negatives of the computed constant terms. -/
def targets : Rows I A B → R :=
  Sum.elim D.value (Sum.elim
    (fun p => -D.network.delta 0 p.1.val p.2)
    (fun p => -tripleMap D.network.M K D.c₀ p.1 p.2))

/-- No admissible parameters are lost in collecting the equations. -/
theorem conditions_iff (v : N → R) :
    D.conditions B v = D.targets B ↔ D.Valid B v := by
  have hf (f : K.F) : D.network.delta v f = 0 ↔
      D.network.defectMap v f = -D.network.delta 0 f := by
    rw [D.network.delta_affine, ← D.network.delta_zero, Pi.add_apply, add_eq_zero_iff_neg_eq]
    exact eq_comm
  have hg : tripleMap D.network.M K (D.network.comparisons v) = 0 ↔
      D.network.comparisonMap v = -tripleMap D.network.M K D.c₀ := by
    rw [D.network.comparison_affine, add_eq_zero_iff_neg_eq]
    exact eq_comm
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i),
      fun f hmem => (hf f).mpr (funext fun a => congrFun h (.inr (.inl (⟨f,hmem⟩,a)))),
      hg.mpr (funext fun g => funext fun a => congrFun h (.inr (.inr (g,a))))⟩
  · rintro ⟨hi, hfix, hcomp⟩
    funext row
    rcases row with i | (⟨f,a⟩ | ⟨g,a⟩)
    · exact congrFun hi i
    · exact congrFun ((hf f.val).mp (hfix _ f.property)) a
    · exact congrFun (congrFun (hg.mp hcomp) g) a

end SHIGURE.Ariadne.Regular.Data
