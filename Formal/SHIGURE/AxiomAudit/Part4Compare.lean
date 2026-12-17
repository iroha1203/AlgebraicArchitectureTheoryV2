import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CompareAllCriterion
import Formal.SHIGURE.Part4.Ariadne.CompareAllLift
import Formal.SHIGURE.Part4.Ariadne.CompareAllNecessary
import Formal.SHIGURE.Part4.Ariadne.CompareAllObjects
import Formal.SHIGURE.Part4.Ariadne.CompareApplyChange
import Formal.SHIGURE.Part4.Ariadne.CompareApplyRaised
import Formal.SHIGURE.Part4.Ariadne.CompareApplyRename
import Formal.SHIGURE.Part4.Ariadne.CompareApplySquare
import Formal.SHIGURE.Part4.Ariadne.CompareLowData
import Formal.SHIGURE.Part4.Ariadne.CompareLowPositive
import Formal.SHIGURE.Part4.Ariadne.CompareLowZero
import Formal.SHIGURE.Part4.Ariadne.CompareRealArrows
import Formal.SHIGURE.Part4.Ariadne.CompareRealData
import Formal.SHIGURE.Part4.Ariadne.CompareRealLift

/-! # Kernel audit for the low-degree criterion of Theorem 11.22 -/

namespace SHIGURE.AxiomAudit.Part4Compare

/-- The Section 11.10 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Recovery.criterion,
  SHIGURE.Ariadne.Recovery.faithful,
  SHIGURE.Ariadne.Recovery.full,
  SHIGURE.Ariadne.Recovery.lift_from_zero,
  SHIGURE.Ariadne.Recovery.iso_zero_of_compare,
  SHIGURE.Ariadne.Recovery.iso_one_of_compare,
  SHIGURE.Ariadne.Recovery.necessary,
  SHIGURE.Ariadne.Recovery.initial,
  SHIGURE.Ariadne.Recovery.essential,
  SHIGURE.Ariadne.Recovery.sufficient,
  SHIGURE.Ariadne.Recovery.compareTo,
  SHIGURE.Ariadne.Recovery.compareTo_value,
  SHIGURE.Ariadne.Recovery.compareTo_label,
  SHIGURE.Ariadne.Recovery.Move.eq_label,
  SHIGURE.Ariadne.Recovery.Move.comp_label,
  SHIGURE.Ariadne.Recovery.functor_ext,
  SHIGURE.Ariadne.Recovery.compareTo_equivalence,
  SHIGURE.Ariadne.Recovery.through_square,
  SHIGURE.Ariadne.TowerMap.raisedRead,
  SHIGURE.Ariadne.TowerMap.raised_read_equivalence,
  SHIGURE.Ariadne.TowerMap.Preserves.raised_defect,
  SHIGURE.Ariadne.TowerMap.Preserves.raised_square,
  SHIGURE.Ariadne.TowerMap.Preserves.raised_equivalence,
  SHIGURE.Ariadne.TowerMap.relabel_equivalence,
  SHIGURE.Ariadne.TowerMap.Preserves.renamed_equivalence,
  SHIGURE.Ariadne.TowerMap.Preserves.native_defect,
  SHIGURE.Ariadne.TowerMap.Preserves.native_square,
  SHIGURE.Ariadne.TowerMap.Preserves.native_equivalence,
  SHIGURE.Ariadne.Recovery.onCycles,
  SHIGURE.Ariadne.Recovery.project_map,
  SHIGURE.Ariadne.Recovery.project_injective,
  SHIGURE.Ariadne.Recovery.iso_iff,
  SHIGURE.Ariadne.Recovery.injective_iff,
  SHIGURE.Ariadne.Recovery.surjective_iff,
  SHIGURE.Ariadne.Recovery.zeroClasses,
  SHIGURE.Ariadne.Recovery.zero_map,
  SHIGURE.Ariadne.Recovery.zero_iff,
  SHIGURE.Ariadne.Recovery.translation_iff,
  SHIGURE.Ariadne.Recovery.actualArrows,
  SHIGURE.Ariadne.Recovery.readSolutions,
  SHIGURE.Ariadne.Recovery.readRepairs,
  SHIGURE.Ariadne.Recovery.read_bijective,
  SHIGURE.Ariadne.Recovery.read_map_bijective,
  SHIGURE.Ariadne.Recovery.read_equivalence,
  SHIGURE.Ariadne.Recovery.actualDefect,
  SHIGURE.Ariadne.Recovery.actual_closed,
  SHIGURE.Ariadne.Recovery.equation,
  SHIGURE.Ariadne.Recovery.actualObjects,
  SHIGURE.Ariadne.Recovery.liftedObjects,
  SHIGURE.Ariadne.Recovery.liftedArrows,
  SHIGURE.Ariadne.Recovery.liftFunctor,
  SHIGURE.Ariadne.Recovery.lift_equivalence
]

end SHIGURE.AxiomAudit.Part4Compare

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Compare
