import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolGlobal
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryAlternating

/-! # The cohomological form of equation (13.6) -/

noncomputable section
namespace SHIGURE.Binary
universe u v w t r z
open Filter Topology

open Protocol.Prefix

/-- Identify the original degree-one obstruction group with the 2-adic quotient. -/
def cohomology : globalComplex.homology 1 ≃ₗ[ℤ] Classes :=
  quotientIso.symm.trans comparison

/-- Evaluate the comparison on the class of any right hand side. -/
theorem cohomology_apply (a : ℕ → ℤ) :
    cohomology (classMap a) = project (total a) := by
  rw [← quotient_apply,cohomology,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    comparison_apply]

end SHIGURE.Binary
