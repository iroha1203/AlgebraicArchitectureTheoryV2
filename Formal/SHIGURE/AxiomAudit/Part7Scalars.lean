import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphBaseChange
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphExtension
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphSpecialization
import Formal.SHIGURE.Part7.LocalReconstruction.PresentationCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingTransport
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphAffineChange
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphAffineCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphAffineRestriction
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphChange
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphExtension
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphQuotient
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphQuotientCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphRestrictions
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphTransport

/-! # Kernel audit for scalar extension and supported restriction of tensor tables (Theorem 22.2a) -/

namespace SHIGURE.AxiomAudit.Part7Scalars

open Reconstruction.PresentedExtension

/-- The actual graph quotient identifies the class of two with zero while preserving one. -/
theorem check_specialization :
    point ℤ (ZMod 2) ℤ 2 = point ℤ (ZMod 2) ℤ 0 ∧
      point ℤ (ZMod 2) ℤ 1 ≠ point ℤ (ZMod 2) ℤ 0 :=
  binary_points

#shigure_assert_standard_axioms_of [
  SHIGURE.Reconstruction.PresentedExtension.induction,
  SHIGURE.Reconstruction.PresentedExtension.map,
  SHIGURE.Reconstruction.PresentedExtension.map_point,
  SHIGURE.Reconstruction.PresentedExtension.map_id,
  SHIGURE.Reconstruction.PresentedExtension.map_comp,
  SHIGURE.Reconstruction.PresentedExtension.natural,
  SHIGURE.Reconstruction.PresentedExtension.change,
  SHIGURE.Reconstruction.PresentedExtension.comparison,
  SHIGURE.Reconstruction.PresentedExtension.comparison_point,
  SHIGURE.Reconstruction.PresentedExtension.changeIso,
  SHIGURE.Reconstruction.PresentedExtension.unit,
  SHIGURE.Reconstruction.PresentedExtension.unit_point,
  SHIGURE.Reconstruction.PresentedExtension.tower,
  SHIGURE.Reconstruction.PresentedExtension.tower_point,
  SHIGURE.Reconstruction.PresentedExtension.tower_smul,
  SHIGURE.Reconstruction.PresentedExtension.tower_tensor,
  SHIGURE.Reconstruction.PresentedExtension.ext_two,
  SHIGURE.Reconstruction.PresentedExtension.unit_natural,
  SHIGURE.Reconstruction.PresentedExtension.tower_natural,
  SHIGURE.Reconstruction.PresentedExtension.unit_first,
  SHIGURE.Reconstruction.PresentedExtension.unit_second,
  SHIGURE.Reconstruction.PresentedExtension.tower_three,
  SHIGURE.Reconstruction.PresentedExtension.Free,
  SHIGURE.Reconstruction.PresentedExtension.relations,
  SHIGURE.Reconstruction.PresentedExtension.Presented,
  SHIGURE.Reconstruction.PresentedExtension.point,
  SHIGURE.Reconstruction.PresentedExtension.point_add,
  SHIGURE.Reconstruction.PresentedExtension.point_smul,
  SHIGURE.Reconstruction.PresentedExtension.point_zero,
  SHIGURE.Reconstruction.PresentedExtension.hom_ext,
  SHIGURE.Reconstruction.PresentedExtension.insert,
  SHIGURE.Reconstruction.PresentedExtension.lift,
  SHIGURE.Reconstruction.PresentedExtension.lift_point,
  SHIGURE.Reconstruction.PresentedExtension.homEquiv,
  SHIGURE.Reconstruction.PresentedExtension.tensorEquiv,
  SHIGURE.Reconstruction.PresentedExtension.tensorEquiv_point,
  SHIGURE.Reconstruction.PresentedExtension.tensorEquiv_symm_tmul,
  SHIGURE.Reconstruction.PresentedExtension.scalar_point,
  SHIGURE.Reconstruction.PresentedExtension.scalar_point_eq_iff,
  SHIGURE.Reconstruction.PresentedExtension.binary_points,
  SHIGURE.Reconstruction.PresentedExtension.double,
  SHIGURE.Reconstruction.PresentedExtension.binary_comparisons,
  SHIGURE.Reconstruction.PresentationCoherence.component,
  SHIGURE.Reconstruction.PresentationCoherence.unit_first,
  SHIGURE.Reconstruction.PresentationCoherence.unit_second,
  SHIGURE.Reconstruction.PresentationCoherence.tower_three,
  SHIGURE.Reconstruction.ReadingTransport.compare_eq,
  SHIGURE.Reconstruction.ReadingTransport.compare_trans,
  SHIGURE.Reconstruction.ReadingTransport.compare_right,
  SHIGURE.Reconstruction.ReadingTransport.compare_left,
  SHIGURE.Reconstruction.ReadingTransport.unit_first,
  SHIGURE.Reconstruction.ReadingTransport.unit_second,
  SHIGURE.Reconstruction.ReadingTransport.tower_three,
  SHIGURE.Reconstruction.ReadingTransport.transport_square,
  SHIGURE.Reconstruction.ReadingTransport.compare,
  SHIGURE.Reconstruction.ReadingTransport.compare_rfl,
  SHIGURE.Reconstruction.ReadingTransport.reading_compare,
  SHIGURE.Reconstruction.ReadingTransport.assembly_compare,
  SHIGURE.Reconstruction.ReadingTransport.compare_unique,
  SHIGURE.Reconstruction.ReadingTransport.unit,
  SHIGURE.Reconstruction.ReadingTransport.composition,
  SHIGURE.Reconstruction.ReadingTransport.unit_compare,
  SHIGURE.Reconstruction.ReadingTransport.composition_compare,
  SHIGURE.Reconstruction.ReadingTransport.reading_composition,
  SHIGURE.Reconstruction.ReadingTransport.assembly_composition,
  SHIGURE.Reconstruction.ReadingTransport.forward,
  SHIGURE.Reconstruction.ReadingTransport.backward,
  SHIGURE.Reconstruction.ReadingTransport.transport,
  SHIGURE.Reconstruction.ReadingTransport.reading,
  SHIGURE.Reconstruction.ReadingTransport.assembly,
  SHIGURE.Reconstruction.ReadingTransport.transport_id,
  SHIGURE.Reconstruction.ReadingTransport.transport_comp,
  SHIGURE.Reconstruction.ReadingTransport.cell,
  SHIGURE.Reconstruction.ReadingTransport.reading_cell,
  SHIGURE.Reconstruction.ReadingTransport.assembly_cell,
  SHIGURE.Reconstruction.ReadingTransport.cell_trans,
  SHIGURE.Reconstruction.ReadingTransport.cell_injective,
  SHIGURE.Reconstruction.TensorGraphs.affineChange,
  SHIGURE.Reconstruction.TensorGraphs.affineChange_assembly,
  SHIGURE.Reconstruction.TensorGraphs.affineChange_reading,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeUnit,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeUnit_assembly,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeUnit_reading,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeTower,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeTower_assembly,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeTower_reading,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeTower_leftUnit,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeTower_rightUnit,
  SHIGURE.Reconstruction.TensorGraphs.affineChangeTower_assoc,
  SHIGURE.Reconstruction.TensorGraphs.restrict_affineProperty,
  SHIGURE.Reconstruction.TensorGraphs.affineReduct,
  SHIGURE.Reconstruction.TensorGraphs.affineReduct_change,
  SHIGURE.Reconstruction.TensorGraphs.affineRestrict,
  SHIGURE.Reconstruction.TensorGraphs.affineRestrict_obj,
  SHIGURE.Reconstruction.TensorGraphs.affineRestrict_reading,
  SHIGURE.Reconstruction.TensorGraphs.affineRestrict_assembly,
  SHIGURE.Reconstruction.TensorGraphs.affineRestrict_change,
  SHIGURE.Reconstruction.PresentedExtension.structureChange,
  SHIGURE.Reconstruction.PresentedExtension.structureChangeIso,
  SHIGURE.Reconstruction.PresentedExtension.change_map,
  SHIGURE.Reconstruction.PresentedExtension.change_map_point,
  SHIGURE.Reconstruction.PresentedExtension.changed_laws,
  SHIGURE.Reconstruction.PresentedExtension.modelChange,
  SHIGURE.Reconstruction.PresentedExtension.modelChangeIso,
  SHIGURE.Reconstruction.TensorGraphs.changeTower_leftUnit,
  SHIGURE.Reconstruction.TensorGraphs.changeTower_rightUnit,
  SHIGURE.Reconstruction.TensorGraphs.changeTower_assoc,
  SHIGURE.Reconstruction.PresentedExtension.carriers,
  SHIGURE.Reconstruction.PresentedExtension.operation,
  SHIGURE.Reconstruction.PresentedExtension.operation_square,
  SHIGURE.Reconstruction.PresentedExtension.operation_point,
  SHIGURE.Reconstruction.PresentedExtension.operation_unique,
  SHIGURE.Reconstruction.PresentedExtension.structureOver,
  SHIGURE.Reconstruction.PresentedExtension.toExtended,
  SHIGURE.Reconstruction.PresentedExtension.structureIso,
  SHIGURE.Reconstruction.PresentedExtension.modelUnit,
  SHIGURE.Reconstruction.PresentedExtension.modelTower,
  SHIGURE.Reconstruction.PresentedExtension.modelTower_comparison,
  SHIGURE.Reconstruction.TensorGraphs.quotientUnit,
  SHIGURE.Reconstruction.TensorGraphs.quotientTower,
  SHIGURE.Reconstruction.TensorGraphs.quotientUnit_assembly,
  SHIGURE.Reconstruction.TensorGraphs.quotientUnit_reading,
  SHIGURE.Reconstruction.TensorGraphs.quotientTower_assembly,
  SHIGURE.Reconstruction.TensorGraphs.quotientTower_reading,
  SHIGURE.Reconstruction.TensorGraphs.quotientTower_leftUnit,
  SHIGURE.Reconstruction.TensorGraphs.quotientTower_rightUnit,
  SHIGURE.Reconstruction.TensorGraphs.quotientTower_assoc,
  SHIGURE.Reconstruction.TensorGraphs.reindex,
  SHIGURE.Reconstruction.TensorGraphs.reindex_carrier,
  SHIGURE.Reconstruction.TensorGraphs.reindex_names,
  SHIGURE.Reconstruction.TensorGraphs.reindex_eq,
  SHIGURE.Reconstruction.TensorGraphs.reindex_reading,
  SHIGURE.Reconstruction.TensorGraphs.reindex_assembly,
  SHIGURE.Reconstruction.TensorGraphs.reindex_map,
  SHIGURE.Reconstruction.TensorGraphs.reindex_identity,
  SHIGURE.Reconstruction.TensorGraphs.reindex_comp,
  SHIGURE.Reconstruction.TensorGraphs.reindex_change,
  SHIGURE.Reconstruction.TensorGraphs.reindex_quotientChange,
  SHIGURE.Reconstruction.TensorGraphs.change,
  SHIGURE.Reconstruction.TensorGraphs.quotientChange,
  SHIGURE.Reconstruction.TensorGraphs.quotientComparison,
  SHIGURE.Reconstruction.TensorGraphs.quotientComparison_assembly,
  SHIGURE.Reconstruction.TensorGraphs.quotientComparison_reading,
  SHIGURE.Reconstruction.TensorGraphs.change_assembly,
  SHIGURE.Reconstruction.TensorGraphs.change_reading,
  SHIGURE.Reconstruction.TensorGraphs.changeUnit,
  SHIGURE.Reconstruction.TensorGraphs.changeTower,
  SHIGURE.Reconstruction.TensorGraphs.changeUnit_assembly,
  SHIGURE.Reconstruction.TensorGraphs.changeUnit_reading,
  SHIGURE.Reconstruction.TensorGraphs.changeTower_assembly,
  SHIGURE.Reconstruction.TensorGraphs.changeTower_reading
]

end SHIGURE.AxiomAudit.Part7Scalars

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part7Scalars
