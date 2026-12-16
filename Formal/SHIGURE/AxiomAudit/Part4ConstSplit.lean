import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitCharts
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitExample
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitNative
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitPoint
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitRead
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitRefine
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitSimultaneous
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitStructure
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitTable

/-! # Kernel audit for simultaneous refinement in Section 10.1 -/

namespace SHIGURE.AxiomAudit.Part4ConstSplit

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.ConstSplit.onCommon,
  SHIGURE.ConstSplit.common_split,
  SHIGURE.ConstSplit.Example.label,
  SHIGURE.ConstSplit.Example.on_open,
  SHIGURE.ConstSplit.Example.contrast,
  SHIGURE.ConstSplit.Example.computed,
  SHIGURE.ConstSplit.native,
  SHIGURE.ConstSplit.native_onSort,
  SHIGURE.ConstSplit.native_id,
  SHIGURE.ConstSplit.native_comp,
  SHIGURE.ConstSplit.nativeIso,
  SHIGURE.ConstSplit.app_apply,
  SHIGURE.ConstSplit.ext,
  SHIGURE.ConstSplit.read_comp,
  SHIGURE.ConstSplit.table,
  SHIGURE.ConstSplit.read,
  SHIGURE.ConstSplit.pull,
  SHIGURE.ConstSplit.read_constant,
  SHIGURE.ConstSplit.read_pull,
  SHIGURE.ConstSplit.commonOpen,
  SHIGURE.ConstSplit.mem_commonOpen_iff,
  SHIGURE.ConstSplit.commonOpen_eq_top,
  SHIGURE.ConstSplit.commonCover,
  SHIGURE.ConstSplit.commonCover_range_subset,
  SHIGURE.ConstSplit.commonRefinement,
  SHIGURE.ConstSplit.readIso,
  SHIGURE.ConstSplit.simultaneous,
  SHIGURE.ConstSplit.simultaneous_inverse,
  SHIGURE.ConstSplit.transitions,
  SHIGURE.ConstSplit.simultaneous_structure,
  SHIGURE.ConstSplit.simultaneous_iso,
  SHIGURE.ConstSplit.neighborhood,
  SHIGURE.ConstSplit.center,
  SHIGURE.ConstSplit.read_eq,
  SHIGURE.ConstSplit.covers,
  SHIGURE.ConstSplit.tableCover
]

end SHIGURE.AxiomAudit.Part4ConstSplit

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ConstSplit
