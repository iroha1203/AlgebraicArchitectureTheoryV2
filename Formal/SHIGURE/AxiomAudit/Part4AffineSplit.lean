import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.AffineSplitCompose
import Formal.SHIGURE.Part4.Ariadne.AffineSplitData
import Formal.SHIGURE.Part4.Ariadne.AffineSplitExample
import Formal.SHIGURE.Part4.Ariadne.AffineSplitLabels
import Formal.SHIGURE.Part4.Ariadne.AffineSplitMoves
import Formal.SHIGURE.Part4.Ariadne.AffineSplitSegments

/-! # Kernel audit for affine subdivisions in Theorem 11.13 -/

namespace SHIGURE.AxiomAudit.Part4AffineSplit

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.AffineTower.composite_value,
  SHIGURE.Ariadne.AffineTower.through,
  SHIGURE.Ariadne.AffineTower.through_bijective,
  SHIGURE.Ariadne.AffineTower.factor,
  SHIGURE.Ariadne.AffineTower.split_unit,
  SHIGURE.Ariadne.AffineTower.midLabel,
  SHIGURE.Ariadne.AffineTower.mid_action,
  SHIGURE.Ariadne.AffineTower.commute_label,
  SHIGURE.Ariadne.AffineTower.left_label,
  SHIGURE.Ariadne.AffineTower.right_label,
  SHIGURE.Ariadne.AffineTower.splitIso,
  SHIGURE.Ariadne.AffineTower.splitObjects,
  SHIGURE.Ariadne.AffineTower.splitObjects_snd,
  SHIGURE.Ariadne.AffineTower.oldHom,
  SHIGURE.Ariadne.AffineTower.oldHom_app,
  SHIGURE.Ariadne.AffineTower.middle_label,
  SHIGURE.Ariadne.AffineTower.first_value,
  SHIGURE.Ariadne.AffineTower.second_value
]

end SHIGURE.AxiomAudit.Part4AffineSplit

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4AffineSplit
