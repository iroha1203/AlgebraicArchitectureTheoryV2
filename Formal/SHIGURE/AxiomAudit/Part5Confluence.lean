import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceAlternating
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceComplex
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceContract
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceCoordinates
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceEval
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceExact
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceFamily
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceIndex
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceInput
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceNatural
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceOrder
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceProduct
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceResolution
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceRestriction
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceRow
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceSign
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceTest
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceTotal
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceUnion

/-! # 命題16.10 の合流比較と有限交代複体の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Confluence

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Confluence.occurrence_subsingleton,
  SHIGURE.Diagnostic.Confluence.coords_alternating,
  SHIGURE.Diagnostic.Confluence.alternating_alternating,
  SHIGURE.Diagnostic.Confluence.alternating_zero_injective,
  SHIGURE.Diagnostic.Confluence.alternating_exact,
  SHIGURE.Diagnostic.Confluence.delta_zero_injective,
  SHIGURE.Diagnostic.Confluence.delta_exact,
  SHIGURE.Diagnostic.Confluence.rowComplex,
  SHIGURE.Diagnostic.Confluence.rowComplex_X,
  SHIGURE.Diagnostic.Confluence.rowComplex_d,
  SHIGURE.Diagnostic.Confluence.rowComplex_exactAt,
  SHIGURE.Diagnostic.Confluence.rowComplex_isZero,
  SHIGURE.Diagnostic.Confluence.delta_contract_add_contract_delta,
  SHIGURE.Diagnostic.Confluence.contract_delta_zero,
  SHIGURE.Diagnostic.Confluence.coords,
  SHIGURE.Diagnostic.Confluence.alternating,
  SHIGURE.Diagnostic.Confluence.alternating_apply,
  SHIGURE.Diagnostic.Confluence.eval_delta,
  SHIGURE.Diagnostic.Confluence.contract,
  SHIGURE.Diagnostic.Confluence.eval_contract,
  SHIGURE.Diagnostic.Gluing.Area.injective_toLocal_one_iff_surjective_toMeet_zero,
  SHIGURE.Diagnostic.Gluing.Area.surjective_toLocal_one_iff_toMeet_one_eq_zero,
  SHIGURE.Diagnostic.Gluing.Area.isIso_toLocal_one_iff,
  SHIGURE.Diagnostic.Input.valueRegion_eq_iUnion,
  SHIGURE.Diagnostic.Input.visible_iUnion_eq_visible,
  SHIGURE.Diagnostic.Input.subset_blocks_valueRegion_iff,
  SHIGURE.Diagnostic.Input.existsUnique_occurrence_valueRegion_iff,
  SHIGURE.Diagnostic.Input.mayerVietorisZeroIso,
  SHIGURE.Diagnostic.Input.mayerVietorisFinZeroIso,
  SHIGURE.Diagnostic.Confluence.Occurrence,
  SHIGURE.Diagnostic.Confluence.blocks_mono,
  SHIGURE.Diagnostic.Confluence.descend,
  SHIGURE.Diagnostic.Confluence.occurrence_ext,
  SHIGURE.Diagnostic.Confluence.intersections,
  SHIGURE.Diagnostic.Input.confluenceArea,
  SHIGURE.Diagnostic.Input.confluenceArea_support,
  SHIGURE.Diagnostic.Input.confluenceArea_values,
  SHIGURE.Diagnostic.Input.valueRegion,
  SHIGURE.Diagnostic.Input.cells_part_valueRegion,
  SHIGURE.Diagnostic.Input.seen_valueRegion_iff,
  SHIGURE.Diagnostic.Input.seen_valueRegion_union_iff,
  SHIGURE.Diagnostic.Input.seen_valueRegion_meet_iff,
  SHIGURE.Diagnostic.Input.valueRegion_eq_union,
  SHIGURE.Diagnostic.Input.cells_part_union_eq_visible,
  SHIGURE.Diagnostic.Input.valueRegionIso,
  SHIGURE.Diagnostic.Input.confluenceUnionIso,
  SHIGURE.Diagnostic.Input.confluence_short,
  SHIGURE.Diagnostic.Input.isIso_confluence_toLocal_one_iff,
  SHIGURE.Diagnostic.Confluence.alternating_descend,
  SHIGURE.Diagnostic.Confluence.intersections_d0,
  SHIGURE.Diagnostic.Confluence.intersections_d1,
  SHIGURE.Diagnostic.Confluence.d0_alternating,
  SHIGURE.Diagnostic.Confluence.d1_alternating,
  SHIGURE.Diagnostic.Confluence.alternatingMap,
  SHIGURE.Diagnostic.Gluing.Area.res_self,
  SHIGURE.Diagnostic.Gluing.Area.res_comp,
  SHIGURE.Diagnostic.Gluing.Area.res_comp_eq_res_comp,
  SHIGURE.Diagnostic.Gluing.Area.resPath,
  SHIGURE.Diagnostic.Gluing.Area.resPath_comp,
  SHIGURE.Diagnostic.Gluing.Area.resPath_eq_res,
  SHIGURE.Diagnostic.Gluing.Area.resPath_eq,
  SHIGURE.Diagnostic.Confluence.Sections,
  SHIGURE.Diagnostic.Confluence.horizontal,
  SHIGURE.Diagnostic.Confluence.horizontal_apply,
  SHIGURE.Diagnostic.Confluence.horizontal_horizontal,
  SHIGURE.Diagnostic.Confluence.horizontal_zero_injective,
  SHIGURE.Diagnostic.Confluence.horizontal_exact,
  SHIGURE.Diagnostic.Confluence.sectionsComplex,
  SHIGURE.Diagnostic.Confluence.sectionsComplex_X,
  SHIGURE.Diagnostic.Confluence.sectionsComplex_d,
  SHIGURE.Diagnostic.Confluence.sectionsComplex_exactAt,
  SHIGURE.Diagnostic.Confluence.sectionsComplex_isZero,
  SHIGURE.Diagnostic.Confluence.differential_mono,
  SHIGURE.Diagnostic.Confluence.differential_exact,
  SHIGURE.Diagnostic.Confluence.mayerVietoris_exactAt,
  SHIGURE.Diagnostic.Confluence.mayerVietoris_isZero,
  SHIGURE.Diagnostic.Confluence.restrict,
  SHIGURE.Diagnostic.Confluence.restrict_comp,
  SHIGURE.Diagnostic.Confluence.delta_delta,
  SHIGURE.Diagnostic.Confluence.delta_restrict,
  SHIGURE.Diagnostic.Confluence.blocks,
  SHIGURE.Diagnostic.Confluence.mem_blocks,
  SHIGURE.Diagnostic.Confluence.Index,
  SHIGURE.Diagnostic.Confluence.Row,
  SHIGURE.Diagnostic.Confluence.eval,
  SHIGURE.Diagnostic.Confluence.eval_eq_zero_of_not_index,
  SHIGURE.Diagnostic.Confluence.eval_add,
  SHIGURE.Diagnostic.Confluence.eval_smul,
  SHIGURE.Diagnostic.Confluence.alt_eq_sum,
  SHIGURE.Diagnostic.Confluence.alt_empty,
  SHIGURE.Diagnostic.Confluence.eval_index,
  SHIGURE.Diagnostic.Confluence.alt,
  SHIGURE.Diagnostic.Confluence.delta,
  SHIGURE.Diagnostic.Confluence.alt_insert_max,
  SHIGURE.Diagnostic.Confluence.alt_alt,
  SHIGURE.Diagnostic.Confluence.pair_blocks,
  SHIGURE.Diagnostic.Confluence.pair_empty,
  SHIGURE.Diagnostic.Confluence.pair_delta,
  SHIGURE.Diagnostic.Confluence.differential,
  SHIGURE.Diagnostic.Confluence.differential_comp,
  SHIGURE.Diagnostic.Confluence.mayerVietoris,
  SHIGURE.Diagnostic.Confluence.mayerVietoris_X,
  SHIGURE.Diagnostic.Confluence.mayerVietoris_d,
  SHIGURE.Diagnostic.Confluence.blocks_nonempty_iff,
  SHIGURE.Diagnostic.Confluence.unionEquiv,
  SHIGURE.Diagnostic.Confluence.unionEquiv_val,
  SHIGURE.Diagnostic.Confluence.unionEquiv_symm_val,
  SHIGURE.Diagnostic.Confluence.unionEquiv_descend,
  SHIGURE.Diagnostic.Confluence.unionCoords,
  SHIGURE.Diagnostic.Confluence.unionCoords_apply,
  SHIGURE.Diagnostic.Confluence.d0_unionCoords,
  SHIGURE.Diagnostic.Confluence.d1_unionCoords,
  SHIGURE.Diagnostic.Confluence.unionIso,
  SHIGURE.Diagnostic.Confluence.unionIso_inv_f_zero,
  SHIGURE.Diagnostic.Confluence.unionIso_inv_f_one,
  SHIGURE.Diagnostic.Confluence.unionIso_inv_f_two
]

end SHIGURE.AxiomAudit.Part5Confluence

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Confluence
