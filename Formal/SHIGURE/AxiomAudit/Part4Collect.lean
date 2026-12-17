import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.CollectData
import Formal.SHIGURE.Part4.Ariadne.CollectDecode
import Formal.SHIGURE.Part4.Ariadne.CollectExample
import Formal.SHIGURE.Part4.Ariadne.CollectGlobal
import Formal.SHIGURE.Part4.Ariadne.CollectOrder
import Formal.SHIGURE.Part4.Ariadne.CollectParentEdge
import Formal.SHIGURE.Part4.Ariadne.CollectParentLabel
import Formal.SHIGURE.Part4.Ariadne.CollectSupports

/-! # Kernel audit for finite recovery in Theorem 11.7 -/

namespace SHIGURE.AxiomAudit.Part4Collect

/-- The Section 11.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Collect.read,
  SHIGURE.Ariadne.Collect.read_eq,
  SHIGURE.Ariadne.Collect.read_none,
  SHIGURE.Ariadne.Collect.join_decode,
  SHIGURE.Ariadne.ReferenceExample.read_loop,
  SHIGURE.Ariadne.Collect.global_edge,
  SHIGURE.Ariadne.Collect.global_vertex,
  SHIGURE.Ariadne.Collect.complete,
  SHIGURE.Ariadne.Collect.absent,
  SHIGURE.Ariadne.Collect.parent_edge,
  SHIGURE.Ariadne.Collect.parent_vertex,
  SHIGURE.Ariadne.Collect.joinAt,
  SHIGURE.Ariadne.Collect.supports,
  SHIGURE.Ariadne.Collect.join_recov
]

end SHIGURE.AxiomAudit.Part4Collect

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Collect
