import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryIntegral
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryExpansion
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The explicit isomorphism of equation (13.6) -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z
open Filter Topology

open CountableTower

/-- The ordinary integers inside the ring of 2-adic integers. -/
def integers : AddSubgroup ℤ_[2] := (Int.castRingHom ℤ_[2]).toAddMonoidHom.range

/-- The target additive quotient of (13.6). -/
abbrev Classes := ℤ_[2] ⧸ integers

/-- Pass to a class modulo ordinary integers. -/
def project : ℤ_[2] →+ Classes := QuotientAddGroup.mk' integers

/-- The two representatives differ by an ordinary integer precisely when
they give the same element of the quotient. -/
theorem project_zero (x : ℤ_[2]) : project x = 0 ↔ ∃ m : ℤ, x = m := by
  have e : project x = 0 ↔ ∃ m : ℤ, (m : ℤ_[2]) = x := QuotientAddGroup.eq_zero_iff x
  exact e.trans (exists_congr fun _ => eq_comm)

/-- The composite on sequences, before descending to the quotient. -/
def image : (ℕ → ℤ) →ₗ[ℤ] Classes := (project.comp total).toIntLinearMap

/-- Identify the entire kernel of the sequence map. -/
theorem relations :
    LinearMap.range (shiftDifference (M := fun _ => ℤ) (doubling ℤ)) = image.ker := by
  ext a
  rw [LinearMap.mem_ker,← Submodule.Quotient.mk_eq_zero]
  exact ((project_zero (total a)).trans (integral_iff a)).symm

/-- Every quotient class comes from an integer sequence. -/
theorem surjective : Function.Surjective image :=
  (QuotientAddGroup.mk'_surjective integers).comp onto

/-- The isomorphism for the doubling tower. -/
def comparison : LimOne (M := fun _ => ℤ) (doubling ℤ) ≃ₗ[ℤ] Classes :=
  (Submodule.quotEquivOfEq _ _ relations).trans
    (image.quotKerEquivOfSurjective surjective)

/-- The representative formula requires no choice of binary expansion. -/
theorem comparison_apply (a : ℕ → ℤ) :
    comparison (Submodule.Quotient.mk a) = project (total a) := by
  rw [comparison,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end SHIGURE.Binary
