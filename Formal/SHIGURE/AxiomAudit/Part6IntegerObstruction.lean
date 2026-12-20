import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Components
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Diagonal
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Examples
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Free
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Hom
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Kernel
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Parity
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Period
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Quotient
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Residues
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Split
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Surjective
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Tests
import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Torsion

/-! # Kernel audit for the integral obstruction, torsion and free summands -/

namespace SHIGURE.AxiomAudit.Part6IntegerObstruction

open IntegerAffineRepair.Obstruction.Torsion
open Matrix

/-- Example 21.26. The even input is solvable and the odd input is not. -/
theorem check_parity :
    (∃ h, D *ᵥ h = rhs 2) ∧ ¬ ∃ h, D *ᵥ h = rhs 1 :=
  positive_negative

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerAffineRepair.Obstruction.exists_correction_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.map_le_range_iff_forall,
  SHIGURE.IntegerAffineRepair.Obstruction.map_le_range_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.hidden_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.rank,
  SHIGURE.IntegerAffineRepair.Obstruction.rank_le_rows,
  SHIGURE.IntegerAffineRepair.Obstruction.U,
  SHIGURE.IntegerAffineRepair.Obstruction.pivot,
  SHIGURE.IntegerAffineRepair.Obstruction.modulus,
  SHIGURE.IntegerAffineRepair.Obstruction.modulus_pos,
  SHIGURE.IntegerAffineRepair.Obstruction.modulus_cast,
  SHIGURE.IntegerAffineRepair.Obstruction.Residues,
  SHIGURE.IntegerAffineRepair.Obstruction.Gamma,
  SHIGURE.IntegerAffineRepair.Obstruction.residue_zero_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.B,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.rhs,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.rhs_apply,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.split_rhs,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.free_vanishes,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.feasible_rhs_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.residue_sufficient,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.positive_negative,
  SHIGURE.IntegerAffineRepair.Obstruction.free_B_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.free_translate,
  SHIGURE.IntegerAffineRepair.Obstruction.free_family_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.free_family_iff_rows,
  SHIGURE.IntegerAffineRepair.Obstruction.torsion,
  SHIGURE.IntegerAffineRepair.Obstruction.torsion_apply,
  SHIGURE.IntegerAffineRepair.Obstruction.free,
  SHIGURE.IntegerAffineRepair.Obstruction.free_apply,
  SHIGURE.IntegerAffineRepair.Obstruction.omega,
  SHIGURE.IntegerAffineRepair.Obstruction.omega_apply,
  SHIGURE.IntegerAffineRepair.Obstruction.omega_zero_iff_parts,
  SHIGURE.IntegerAffineRepair.Obstruction.torsion_zero_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.free_zero_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.omega_eq_zero_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.ker_omega,
  SHIGURE.IntegerAffineRepair.Obstruction.omega_eq_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.read,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.Valid,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.valid_some,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.read_zero_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.valid_none,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.output_pair,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.decision_sufficient,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.valid_double,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.no_common,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.no_selection,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.answer,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.answer_valid,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.full_selection,
  SHIGURE.IntegerAffineRepair.Obstruction.Parity.selects_iff_injective,
  SHIGURE.IntegerAffineRepair.Obstruction.Period.period,
  SHIGURE.IntegerAffineRepair.Obstruction.Period.period_pos,
  SHIGURE.IntegerAffineRepair.Obstruction.Period.dvd_period,
  SHIGURE.IntegerAffineRepair.Obstruction.Period.equal_readings,
  SHIGURE.IntegerAffineRepair.Obstruction.Period.obstruction_pair,
  SHIGURE.IntegerAffineRepair.Obstruction.Period.insufficient,
  SHIGURE.IntegerAffineRepair.Obstruction.Period.direct_insufficient,
  SHIGURE.IntegerAffineRepair.Obstruction.Cokernel,
  SHIGURE.IntegerAffineRepair.Obstruction.equivOfSection,
  SHIGURE.IntegerAffineRepair.Obstruction.cokernelEquiv,
  SHIGURE.IntegerAffineRepair.Obstruction.cokernelEquiv_mk,
  SHIGURE.IntegerAffineRepair.Obstruction.cokernelEquiv_symm,
  SHIGURE.IntegerAffineRepair.Obstruction.residueFintype,
  SHIGURE.IntegerAffineRepair.Obstruction.finite_residues,
  SHIGURE.IntegerAffineRepair.Obstruction.residueReading,
  SHIGURE.IntegerAffineRepair.Obstruction.residueReading_apply,
  SHIGURE.IntegerAffineRepair.Obstruction.torsion_rhs,
  SHIGURE.IntegerAffineRepair.Obstruction.passes,
  SHIGURE.IntegerAffineRepair.Obstruction.passes_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.feasible_iff_passes_and_free,
  SHIGURE.IntegerAffineRepair.Obstruction.passes_iff_feasible,
  SHIGURE.IntegerAffineRepair.Obstruction.DirectGamma,
  SHIGURE.IntegerAffineRepair.Obstruction.productEquiv,
  SHIGURE.IntegerAffineRepair.Obstruction.directSumEquiv,
  SHIGURE.IntegerAffineRepair.Obstruction.directSumEquiv_mk,
  SHIGURE.IntegerAffineRepair.Obstruction.representative,
  SHIGURE.IntegerAffineRepair.Obstruction.U_representative,
  SHIGURE.IntegerAffineRepair.Obstruction.omega_representative,
  SHIGURE.IntegerAffineRepair.Obstruction.omega_surjective,
  SHIGURE.IntegerAffineRepair.Obstruction.residue_sufficient,
  SHIGURE.IntegerAffineRepair.Obstruction.passes_on_translate,
  SHIGURE.IntegerAffineRepair.Obstruction.translated_sufficient,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.D,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.obstruction,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.rep,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.obstruction_rep,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.equation_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.feasible_iff,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.obstruction_kernel,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.split,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.split_mk,
  SHIGURE.IntegerAffineRepair.Obstruction.Torsion.free_nonzero
]

end SHIGURE.AxiomAudit.Part6IntegerObstruction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6IntegerObstruction
