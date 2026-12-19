import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.RestrictionArithmetic
import Formal.SHIGURE.Part5.Transport.RestrictionCandidate
import Formal.SHIGURE.Part5.Transport.RestrictionCoefficient
import Formal.SHIGURE.Part5.Transport.RestrictionCoefficientComparison
import Formal.SHIGURE.Part5.Transport.RestrictionComparison
import Formal.SHIGURE.Part5.Transport.RestrictionData
import Formal.SHIGURE.Part5.Transport.RestrictionExtract
import Formal.SHIGURE.Part5.Transport.RestrictionLabel
import Formal.SHIGURE.Part5.Transport.RestrictionParameter
import Formal.SHIGURE.Part5.Transport.RestrictionPlan
import Formal.SHIGURE.Part5.Transport.RestrictionProper
import Formal.SHIGURE.Part5.Transport.RestrictionRaw
import Formal.SHIGURE.Part5.Transport.RestrictionSlots
import Formal.SHIGURE.Part5.Transport.RestrictionTree
import Formal.SHIGURE.Part5.Transport.RestrictionWitness

/-! # 第14章 §14.5　多項式記録の宣言制限の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Restriction

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Constraint.Restriction.retained_eval,
  SHIGURE.Transport.Constraint.Restriction.retained_tree,
  SHIGURE.Transport.Constraint.Restriction.select,
  SHIGURE.Transport.Constraint.Restriction.compare,
  SHIGURE.Transport.Constraint.Restriction.cut,
  SHIGURE.Transport.Constraint.Restriction.select_obj,
  SHIGURE.Transport.Constraint.Restriction.select_change,
  SHIGURE.Transport.Constraint.Restriction.change_id,
  SHIGURE.Transport.Constraint.Restriction.change_comp,
  SHIGURE.Transport.Constraint.Restriction.rawMap_id,
  SHIGURE.Transport.Constraint.Restriction.rawMap_comp,
  SHIGURE.Transport.Constraint.Restriction.rawChange_id,
  SHIGURE.Transport.Constraint.Restriction.rawChange_comp,
  SHIGURE.Transport.Constraint.Restriction.witness_id,
  SHIGURE.Transport.Constraint.Restriction.witness_comp,
  SHIGURE.Transport.Constraint.Restriction.rawWitness_id,
  SHIGURE.Transport.Constraint.Restriction.rawWitness_comp,
  SHIGURE.Transport.Constraint.Restriction.change_square,
  SHIGURE.Transport.Constraint.Restriction.rawChange_square,
  SHIGURE.Transport.Constraint.Restriction.rawMap_square,
  SHIGURE.Transport.Constraint.Restriction.witness_square,
  SHIGURE.Transport.Constraint.Restriction.rawWitness_square,
  SHIGURE.Transport.Constraint.Restriction.labelMap_id,
  SHIGURE.Transport.Constraint.Restriction.labelMap_comp,
  SHIGURE.Transport.Constraint.Restriction.labelMap_symm,
  SHIGURE.Transport.Constraint.Restriction.labelMap_square,
  SHIGURE.Transport.Constraint.Restriction.comparison_heq,
  SHIGURE.Transport.Constraint.Restriction.send_id,
  SHIGURE.Transport.Constraint.Restriction.send_comp,
  SHIGURE.Transport.Constraint.Restriction.send_square,
  SHIGURE.Transport.Constraint.Restriction.comparison_square,
  SHIGURE.Transport.Constraint.Restriction.narrow,
  SHIGURE.Transport.Constraint.Restriction.normalLabel_select,
  SHIGURE.Transport.Constraint.Restriction.select_square,
  SHIGURE.Transport.Constraint.Restriction.cut_change,
  SHIGURE.Transport.Constraint.Restriction.restrictData_change,
  SHIGURE.Transport.Constraint.Restriction.typeSelect,
  SHIGURE.Transport.Constraint.Restriction.dataSelect,
  SHIGURE.Transport.Constraint.Restriction.data_square,
  SHIGURE.Transport.Constraint.Restriction.rawDataSelect,
  SHIGURE.Transport.Constraint.Restriction.rawData_square,
  SHIGURE.Transport.Constraint.Restriction.extract,
  SHIGURE.Transport.Constraint.Restriction.back,
  SHIGURE.Transport.Constraint.Restriction.back_index,
  SHIGURE.Transport.Constraint.Restriction.back_points,
  SHIGURE.Transport.Constraint.Restriction.extract_back,
  SHIGURE.Transport.Constraint.Restriction.extract_index,
  SHIGURE.Transport.Constraint.Restriction.extract_points,
  SHIGURE.Transport.Constraint.Restriction.sortForget,
  SHIGURE.Transport.Constraint.Restriction.rank_sortForget,
  SHIGURE.Transport.Constraint.Restriction.labelSelect,
  SHIGURE.Transport.Constraint.Restriction.pointForget,
  SHIGURE.Transport.Constraint.Restriction.pointForget_injective,
  SHIGURE.Transport.Constraint.Restriction.act_labelSelect,
  SHIGURE.Transport.Constraint.Restriction.labelSelect_map,
  SHIGURE.Transport.Constraint.Restriction.labelSelect_identity,
  SHIGURE.Transport.Constraint.Restriction.labelSelect_trans,
  SHIGURE.Transport.Constraint.Restriction.labelSelect_symm,
  SHIGURE.Transport.Constraint.Restriction.retained,
  SHIGURE.Transport.Constraint.Restriction.selectParameter,
  SHIGURE.Transport.Constraint.Restriction.parameterMap,
  SHIGURE.Transport.Constraint.Restriction.selectParameter_change,
  SHIGURE.Transport.Constraint.Restriction.param,
  SHIGURE.Transport.Constraint.Restriction.param_change,
  SHIGURE.Transport.Constraint.Restriction.param_rawChange,
  SHIGURE.Transport.Constraint.Restriction.Selection,
  SHIGURE.Transport.Constraint.Restriction.Selection.spec,
  SHIGURE.Transport.Constraint.Restriction.Plan,
  SHIGURE.Transport.Constraint.Restriction.smaller,
  SHIGURE.Transport.Constraint.Restriction.Example.proper,
  SHIGURE.Transport.Constraint.Restriction.Example.record,
  SHIGURE.Transport.Constraint.Restriction.Example.retained,
  SHIGURE.Transport.Constraint.Restriction.Example.omitted,
  SHIGURE.Transport.Constraint.Restriction.Example.reduced,
  SHIGURE.Transport.Constraint.Restriction.Example.component,
  SHIGURE.Transport.Constraint.Restriction.rawCut,
  SHIGURE.Transport.Constraint.Restriction.rawSelect,
  SHIGURE.Transport.Constraint.Restriction.rawCut_change,
  SHIGURE.Transport.Constraint.Restriction.cut_data,
  SHIGURE.Transport.Constraint.Restriction.rawSelect_change,
  SHIGURE.Transport.Constraint.Restriction.normal_select,
  SHIGURE.Transport.Constraint.Restriction.valid_select,
  SHIGURE.Transport.Constraint.Restriction.record_change,
  SHIGURE.Transport.Constraint.Restriction.typ,
  SHIGURE.Transport.Constraint.Restriction.restrictData,
  SHIGURE.Transport.Constraint.Restriction.slot_change,
  SHIGURE.Transport.Constraint.Restriction.trees,
  SHIGURE.Transport.Constraint.Restriction.tree_square,
  SHIGURE.Transport.Constraint.Restriction.retype,
  SHIGURE.Transport.Constraint.Restriction.onWitness,
  SHIGURE.Transport.Constraint.Restriction.onWitness_square,
  SHIGURE.Transport.Constraint.Restriction.select_witness,
  SHIGURE.Transport.Constraint.Restriction.select_rawWitness
]

end SHIGURE.AxiomAudit.Part5Restriction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Restriction
