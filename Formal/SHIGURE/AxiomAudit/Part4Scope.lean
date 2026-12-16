import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ScopeArrow
import Formal.SHIGURE.Part4.Ariadne.ScopeComplex
import Formal.SHIGURE.Part4.Ariadne.ScopeData
import Formal.SHIGURE.Part4.Ariadne.ScopeExample
import Formal.SHIGURE.Part4.Ariadne.ScopeFixed
import Formal.SHIGURE.Part4.Ariadne.ScopeFour
import Formal.SHIGURE.Part4.Ariadne.ScopeInclusion
import Formal.SHIGURE.Part4.Ariadne.ScopeNative
import Formal.SHIGURE.Part4.Ariadne.ScopeNaturality
import Formal.SHIGURE.Part4.Ariadne.ScopeRelative
import Formal.SHIGURE.Part4.Ariadne.ScopeVertexExample

/-! # Kernel audit for fixed and scoped cochains in Construction 11.2 and Definition 11.4 -/

namespace SHIGURE.AxiomAudit.Part4Scope

/-- The Sections 11.1 and 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Layout.terms,
  SHIGURE.Ariadne.Layout.maps,
  SHIGURE.Ariadne.Layout.component,
  SHIGURE.Ariadne.Layout.component_comm,
  SHIGURE.Ariadne.Layout.scopeMap,
  SHIGURE.Ariadne.Layout.scopeMap_f,
  SHIGURE.Ariadne.Layout.scopeMap_zero,
  SHIGURE.Ariadne.Layout.scopeMap_one,
  SHIGURE.Ariadne.Layout.scopeMap_two,
  SHIGURE.Ariadne.Layout.scopeMap_three,
  SHIGURE.Ariadne.Layout.scopeMap_tail,
  SHIGURE.Ariadne.Layout.scopeMap_id,
  SHIGURE.Ariadne.Layout.scopeMap_comp,
  SHIGURE.Ariadne.Layout.d0,
  SHIGURE.Ariadne.Layout.d1,
  SHIGURE.Ariadne.Layout.d2,
  SHIGURE.Ariadne.Layout.d0_val,
  SHIGURE.Ariadne.Layout.d1_val,
  SHIGURE.Ariadne.Layout.d2_val,
  SHIGURE.Ariadne.Layout.d1_d0,
  SHIGURE.Ariadne.Layout.d2_d1,
  SHIGURE.Ariadne.Layout.equation_iff,
  SHIGURE.Ariadne.Layout,
  SHIGURE.Ariadne.Layout.Candidate,
  SHIGURE.Ariadne.Layout.always,
  SHIGURE.Ariadne.Layout.partition,
  SHIGURE.Ariadne.Layout.disjoint,
  SHIGURE.Ariadne.Layout.C1,
  SHIGURE.Ariadne.Layout.C0,
  SHIGURE.Ariadne.Layout.mem_C1,
  SHIGURE.Ariadne.Layout.mem_C0,
  SHIGURE.Ariadne.Layout.C2,
  SHIGURE.Ariadne.Layout.C3,
  SHIGURE.Ariadne.ReferenceExample.fixed_test,
  SHIGURE.Ariadne.ReferenceExample.layout,
  SHIGURE.Ariadne.ReferenceExample.fixed_loop,
  SHIGURE.Ariadne.ReferenceExample.permitted,
  SHIGURE.Ariadne.ReferenceExample.forbidden,
  SHIGURE.Ariadne.Closed.rel0,
  SHIGURE.Ariadne.Closed.rel1,
  SHIGURE.Ariadne.Closed.rel2,
  SHIGURE.Ariadne.Closed.rel3,
  SHIGURE.Ariadne.Closed.Fixed,
  SHIGURE.Ariadne.Closed.fixed_iff,
  SHIGURE.Ariadne.Closed.defect,
  SHIGURE.Ariadne.Four.raised,
  SHIGURE.Ariadne.Four.raised_down,
  SHIGURE.Ariadne.Four.obj,
  SHIGURE.Ariadne.Four.diff,
  SHIGURE.Ariadne.Four.sq,
  SHIGURE.Ariadne.Four.bundle,
  SHIGURE.Ariadne.Four.bundle_d,
  SHIGURE.Ariadne.Layout.C1_mono,
  SHIGURE.Ariadne.Layout.C0_mono,
  SHIGURE.Ariadne.Layout.inc0,
  SHIGURE.Ariadne.Layout.inc1,
  SHIGURE.Ariadne.Layout.inc0_val,
  SHIGURE.Ariadne.Layout.inc1_val,
  SHIGURE.Ariadne.Layout.inc0_injective,
  SHIGURE.Ariadne.Layout.inc1_injective,
  SHIGURE.Ariadne.Layout.inc0_refl,
  SHIGURE.Ariadne.Layout.inc1_refl,
  SHIGURE.Ariadne.Layout.inc0_trans,
  SHIGURE.Ariadne.Layout.inc1_trans,
  SHIGURE.Ariadne.Layout.C1_univ,
  SHIGURE.Ariadne.Layout.C0_univ,
  SHIGURE.Ariadne.Closed.relative,
  SHIGURE.Ariadne.Closed.relative_d,
  SHIGURE.Ariadne.Layout.scopedComplex,
  SHIGURE.Ariadne.Layout.scoped_d,
  SHIGURE.Ariadne.Layout.d0_inc0,
  SHIGURE.Ariadne.Layout.d1_inc1,
  SHIGURE.Ariadne.Layout.mem_C0_of_difference,
  SHIGURE.Ariadne.Closed.rd0,
  SHIGURE.Ariadne.Closed.rd1,
  SHIGURE.Ariadne.Closed.rd2,
  SHIGURE.Ariadne.Closed.rd1_rd0,
  SHIGURE.Ariadne.Closed.rd2_rd1,
  SHIGURE.Ariadne.Closed.defect_closed,
  SHIGURE.Ariadne.ScopeVertexExample.quiver,
  SHIGURE.Ariadne.ScopeVertexExample.cells,
  SHIGURE.Ariadne.ScopeVertexExample.cells_isFinite,
  SHIGURE.Ariadne.ScopeVertexExample.source,
  SHIGURE.Ariadne.ScopeVertexExample.edge,
  SHIGURE.Ariadne.ScopeVertexExample.layout,
  SHIGURE.Ariadne.ScopeVertexExample.candidate,
  SHIGURE.Ariadne.ScopeVertexExample.selection,
  SHIGURE.Ariadne.ScopeVertexExample.base_eq_id,
  SHIGURE.Ariadne.ScopeVertexExample.edge_transport,
  SHIGURE.Ariadne.ScopeVertexExample.frame,
  SHIGURE.Ariadne.ScopeVertexExample.coherent,
  SHIGURE.Ariadne.ScopeVertexExample.fixed,
  SHIGURE.Ariadne.ScopeVertexExample.shift,
  SHIGURE.Ariadne.ScopeVertexExample.shift_relative,
  SHIGURE.Ariadne.ScopeVertexExample.d0_edge,
  SHIGURE.Ariadne.ScopeVertexExample.corrected_edge,
  SHIGURE.Ariadne.ScopeVertexExample.shift_not_mem_empty,
  SHIGURE.Ariadne.ScopeVertexExample.shift_mem_univ
]

end SHIGURE.AxiomAudit.Part4Scope

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Scope
