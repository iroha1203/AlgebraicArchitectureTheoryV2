import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelExamples
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelFactors
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTables
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelUniqueness

/-! # Kernel audit for unique recovery from bounded public words (Theorem 23.9) -/

namespace SHIGURE.AxiomAudit.Part7Uniqueness

open CategoryTheory MinimalScheme MinimalScheme.RankOneHankel

/-- Negating the state basis preserves the table. Killing the loop changes it. -/
theorem check_projector :
    publicTable signed.obj 0 = publicTable fixed.obj 0 ∧
      publicTable fixed.obj 0 ≠ publicTable killed.obj 0 ∧ ¬ Nonempty (fixed ≅ killed) :=
  ⟨signed_publicTable.2.2, killed_publicTable.2⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.MinimalScheme.RankOneHankel.Loop,
  SHIGURE.MinimalScheme.RankOneHankel.system,
  SHIGURE.MinimalScheme.RankOneHankel.signedSystem,
  SHIGURE.MinimalScheme.RankOneHankel.signed_table,
  SHIGURE.MinimalScheme.RankOneHankel.line_nonzero,
  SHIGURE.MinimalScheme.RankOneHankel.unshifted_eq,
  SHIGURE.MinimalScheme.RankOneHankel.shifted_ne,
  SHIGURE.MinimalScheme.map_eq_of_natIso,
  SHIGURE.MinimalScheme.compare_image_factors,
  SHIGURE.MinimalScheme.moduleHom_eq_of_open_pullbacks,
  SHIGURE.MinimalScheme.mono_of_open_retractions,
  SHIGURE.MinimalScheme.carrier_iso_of_publicTable,
  SHIGURE.MinimalScheme.input_comm_of_reach,
  SHIGURE.MinimalScheme.observe_comm_of_observation,
  SHIGURE.MinimalScheme.operation_comm_of_publicTable,
  SHIGURE.MinimalScheme.publicWord,
  SHIGURE.MinimalScheme.hankelMap,
  SHIGURE.MinimalScheme.shiftedHankelMap,
  SHIGURE.MinimalScheme.publicTable,
  SHIGURE.MinimalScheme.publicTable_entry,
  SHIGURE.MinimalScheme.wordColumn,
  SHIGURE.MinimalScheme.wordRow,
  SHIGURE.MinimalScheme.HankelTable.ext,
  SHIGURE.MinimalScheme.HankelTable.append_length_le,
  SHIGURE.MinimalScheme.HankelTable.shifted_length_le,
  SHIGURE.MinimalScheme.HankelTable.hankelMap,
  SHIGURE.MinimalScheme.HankelTable.shiftedHankelMap,
  SHIGURE.MinimalScheme.HankelTable.hankelMap_component,
  SHIGURE.MinimalScheme.HankelTable.shiftedHankelMap_component,
  SHIGURE.MinimalScheme.HankelTable.split,
  SHIGURE.MinimalScheme.HankelTable.ext_of_hankel,
  SHIGURE.MinimalScheme.evaluate_append,
  SHIGURE.MinimalScheme.hankelMap_component,
  SHIGURE.MinimalScheme.shiftedHankelMap_component,
  SHIGURE.MinimalScheme.publicTable_hankelMap,
  SHIGURE.MinimalScheme.publicTable_shiftedHankelMap,
  SHIGURE.MinimalScheme.LinearSystem.Hom.publicWord_eq,
  SHIGURE.MinimalScheme.LinearSystem.Hom.publicTable_eq,
  SHIGURE.MinimalScheme.RankOneHankel.isMinimal,
  SHIGURE.MinimalScheme.RankOneHankel.projector,
  SHIGURE.MinimalScheme.RankOneHankel.Family,
  SHIGURE.MinimalScheme.RankOneHankel.realization,
  SHIGURE.MinimalScheme.RankOneHankel.fixed,
  SHIGURE.MinimalScheme.RankOneHankel.killed,
  SHIGURE.MinimalScheme.RankOneHankel.signed,
  SHIGURE.MinimalScheme.RankOneHankel.signed_publicTable,
  SHIGURE.MinimalScheme.RankOneHankel.killed_publicTable,
  SHIGURE.MinimalScheme.HankelTable.pullback,
  SHIGURE.MinimalScheme.publicWord_pullback,
  SHIGURE.MinimalScheme.publicTable_pullback,
  SHIGURE.MinimalScheme.publicTable_eq_iff_hankel,
  SHIGURE.MinimalScheme.publicTable_length,
  SHIGURE.MinimalScheme.publicTable_eq_iff_bounded,
  SHIGURE.MinimalScheme.IsMinimal.observation_mono,
  SHIGURE.MinimalScheme.systemIsoOfTable,
  SHIGURE.MinimalScheme.iso_iff_bounded_on_minimalLocus,
  SHIGURE.MinimalScheme.minimalIsoOfTable,
  SHIGURE.MinimalScheme.minimal_iso_iff_bounded,
  SHIGURE.MinimalScheme.minimal_iso_unique,
  SHIGURE.MinimalScheme.minimal_table_pullback,
  SHIGURE.MinimalScheme.minimalIsoOfTable_pullback,
  SHIGURE.MinimalScheme.minimal_iso_glue
]

end SHIGURE.AxiomAudit.Part7Uniqueness

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Uniqueness
