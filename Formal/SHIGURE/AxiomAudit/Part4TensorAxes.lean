import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveCompare
import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveData
import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveDiagonal
import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveExample
import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisBase
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisBundles
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisCover
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisEdge
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisExchange
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisRestriction
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisTests

/-! # Kernel audit for the two tensor axes of Definition 10.4 -/

namespace SHIGURE.AxiomAudit.Part4TensorAxes

/-- The Section 10.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DomainCover.Nerve.pack,
  SHIGURE.DomainCover.Nerve.encode,
  SHIGURE.DomainCover.Nerve.pairs,
  SHIGURE.DomainCover.Nerve.fullyFaithfulEncode,
  SHIGURE.DomainCover.Nerve.encode_equiv,
  SHIGURE.DomainCover.Nerve.compare,
  SHIGURE.DomainCover.Nerve.compare_equiv,
  SHIGURE.DomainCover.Nerve.Charts,
  SHIGURE.DomainCover.Nerve.Overlaps,
  SHIGURE.DomainCover.Nerve.flat_fst,
  SHIGURE.DomainCover.Nerve.flat_snd,
  SHIGURE.DomainCover.Nerve.source,
  SHIGURE.DomainCover.Nerve.target,
  SHIGURE.DomainCover.Nerve.Raw,
  SHIGURE.DomainCover.Nerve.underlying,
  SHIGURE.DomainCover.Nerve.coherent,
  SHIGURE.DomainCover.Nerve.alter,
  SHIGURE.DomainCover.Nerve.alter_eq_id,
  SHIGURE.DomainCover.Nerve.Example.sign_example,
  SHIGURE.DomainCover.Nerve.Example.unit_contrast,
  SHIGURE.DomainCover.Nerve.Example.collapse_contrast,
  SHIGURE.DomainCover.Nerve.transport,
  SHIGURE.DomainCover.Nerve.compare_fullyFaithful,
  SHIGURE.DomainCover.Nerve.underlying_compare,
  SHIGURE.DomainCover.Nerve.compare_obj,
  SHIGURE.DomainCover.Nerve.compare_map,
  SHIGURE.DomainCover.Nerve.compare_zariski,
  SHIGURE.TensorAxis.edge,
  SHIGURE.TensorAxis.baseCharts,
  SHIGURE.TensorAxis.basePairs,
  SHIGURE.TensorAxis.baseChange,
  SHIGURE.TensorAxis.baseChange_map_sort,
  SHIGURE.TensorAxis.module_ext,
  SHIGURE.TensorAxis.flat_member,
  SHIGURE.TensorAxis.valid_baseChange,
  SHIGURE.TensorAxis.valid_iff_family,
  SHIGURE.TensorAxis.valid_iff_fppf,
  SHIGURE.TensorAxis.valid_iff_openCover,
  SHIGURE.TensorAxis.edge_baseChange,
  SHIGURE.TensorAxis.edge_compare,
  SHIGURE.TensorAxis.Example.family_contrast,
  SHIGURE.TensorAxis.baseCompareIso,
  SHIGURE.TensorAxis.baseCompareIso_hom,
  SHIGURE.TensorAxis.baseChange_hom_ext,
  SHIGURE.TensorAxis.fppf_hom_ext,
  SHIGURE.TensorAxis.openCover_hom_ext,
  SHIGURE.TensorAxis.exchange,
  SHIGURE.TensorAxis.exchange_hom,
  SHIGURE.TensorAxis.hom_ext,
  SHIGURE.TensorAxis.component_hom,
  SHIGURE.TensorAxis.valid_iff_edges
]

end SHIGURE.AxiomAudit.Part4TensorAxes

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorAxes
