import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolDefectValue

/-! # The signed comparison on every representative in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol Milnor CountableTower CountableTower.Tower
namespace Prefix
variable (b : ℕ → ℤ)

/-- Transport the full sequence through the inverse terminal isomorphisms. -/
def stageClasses : (cohomology level restriction 0).Sections :=
  fun n => (terminalIso n).symm (b n)

/-- The actual second column has these components in product cohomology. -/
theorem read_defect :
    read level restriction 0 (project _ _ (defect b)) = stageClasses b := by
  funext n
  rw [read_project]
  apply (terminalIso n).injective
  change (Pair.kernel (matrix n) (project (level n) 0 _)).val ⟨n,Nat.le_refl n⟩ =
    terminalIso n ((terminalIso n).symm (b n))
  rw [AddEquiv.apply_symm_apply,Pair.kernel_project]
  exact defect_last b n

/-- Quotient by the shift difference with the tower's given module structure. -/
def toL1 {R : Type} [CommRing R] (T : Tower.{0,0} R) (x : T.Sections) : T.L1 :=
  Submodule.Quotient.mk x

/-- The actual map of (13.2) sends the class of b to the class of b,
with the fixed terminal coordinates, including the sign. -/
theorem left_apply :
    exactRow.f (toL1 (cohomology level restriction 0) (stageClasses b)) = classMap b := by
  haveI : QuasiIso totalMap := original_quasi level restriction cutMap
    (integer_compatible _) (integer_onto _) (regrade_recovers _ _ _ _ (Equations.recovers _))
  change (identify level restriction totalMap 1).symm
    (left level restriction 1 (toL1 (cohomology level restriction 0) (stageClasses b))) = _
  rw [LinearEquiv.symm_apply_eq,← read_defect]
  exact (left_mk level restriction 1 (project _ _ (defect b))).trans
    ((connecting_project level restriction 1 (defect b)).trans
      ((defect_class b).symm.trans (project_map totalMap 1 (rightHand b)).symm))

end Prefix

end SHIGURE.Protocol
