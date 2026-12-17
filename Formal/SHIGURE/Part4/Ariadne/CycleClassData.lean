import Formal.SHIGURE.Part4.Ariadne.CycleInputArrows
import Formal.SHIGURE.Part4.Ariadne.ClassifyDifference
import Formal.SHIGURE.Part4.Ariadne.FaceQuotientLinear

/-! # The kernel and cokernel of the return shift in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (T : A ≃ₗ[F] A)

/-- The change of the return displacement caused by the initial label. -/
def changeMap : A →ₗ[F] A := LinearMap.id - T.toLinearMap

/-- The fixed vectors of the transport. -/
abbrev Fixed := LinearMap.ker (changeMap T)

/-- The quotient of all displacements by changes from the initial vertex. -/
abbrev Classes := A ⧸ LinearMap.range (changeMap T)

/-- The quotient map from the entire plane. -/
abbrev project := (LinearMap.range (changeMap T)).mkQ

/-- Two displacements represent the same class precisely when one
is obtained from the other by an initial translation. -/
theorem project_eq (x y : A) :
    project T x = project T y ↔ ∃ s : A, y = x + (s - T s) := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, project, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨s,h⟩ => ⟨s, (sub_eq_iff_eq_add'.mp h.symm)⟩,
    fun ⟨s,h⟩ => ⟨s, (sub_eq_iff_eq_add'.mpr h).symm⟩⟩

/-- A fixed vector is exactly a vector in the kernel of 1-T. -/
theorem mem_fixed (a : A) : a ∈ Fixed T ↔ a = T a :=
  (LinearMap.mem_ker.trans sub_eq_zero)

end SHIGURE.Ariadne.RoundTrip
