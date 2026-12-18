import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNames
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeDiagram
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeEdge
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeEquivalence
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeIdentify
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeMapTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeMaps
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeMeet
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeObjectTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativePairs
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeRealize
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeSquare
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeView
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopRegions
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopRestrict

/-! # Kernel audit for the declaration cover of Proposition 12.18 -/

namespace SHIGURE.AxiomAudit.Part4LoopNative

/-- The Proposition 12.18 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Banded.Loop.Native.source,
  SHIGURE.Banded.Loop.Native.chosen,
  SHIGURE.Banded.Loop.Native.available,
  SHIGURE.Banded.Loop.Native.model,
  SHIGURE.Banded.Loop.Native.model_of,
  SHIGURE.Banded.Loop.Native.diagram,
  SHIGURE.Banded.Loop.Native.nativeGroupoid,
  SHIGURE.Banded.Loop.Native.edge,
  SHIGURE.Banded.Loop.Native.edge_pull,
  SHIGURE.Banded.Loop.Native.criterion,
  SHIGURE.Banded.Loop.Native.equivalence,
  SHIGURE.Banded.Loop.Native.assembled,
  SHIGURE.Banded.Loop.Native.alignment,
  SHIGURE.Banded.Loop.Native.alignment_read,
  SHIGURE.Banded.Loop.Native.Test.sourceObject,
  SHIGURE.Banded.Loop.Native.Test.comparisons,
  SHIGURE.Banded.Loop.Native.Test.swap_recovered,
  SHIGURE.Banded.Loop.Native.patchesIso,
  SHIGURE.Banded.Loop.Native.descend,
  SHIGURE.Banded.Loop.Native.recover,
  SHIGURE.Banded.Loop.Native.descent,
  SHIGURE.Banded.Loop.Native.meet,
  SHIGURE.Banded.Loop.Native.context_meet,
  SHIGURE.Banded.Loop.Native.double,
  SHIGURE.Banded.Loop.Native.common,
  SHIGURE.Banded.Loop.Native.left,
  SHIGURE.Banded.Loop.Native.right,
  SHIGURE.Banded.Loop.Native.Test.reassemble,
  SHIGURE.Banded.Loop.Native.Test.correction,
  SHIGURE.Banded.Loop.Native.pairs,
  SHIGURE.Banded.Loop.Native.datum,
  SHIGURE.Banded.Loop.Native.datum_entry,
  SHIGURE.Banded.Loop.Native.square,
  SHIGURE.Banded.Loop.Native.restored,
  SHIGURE.Banded.Loop.Native.effective,
  SHIGURE.Banded.Loop.Native.matched,
  SHIGURE.Banded.Loop.Native.Test.both,
  SHIGURE.Banded.Loop.Native.Test.identify,
  SHIGURE.Banded.Loop.Native.Test.excludes,
  SHIGURE.Banded.Loop.Native.view,
  SHIGURE.Banded.Loop.Native.view_read,
  SHIGURE.Banded.Loop.Native.patches,
  SHIGURE.Banded.Loop.Native.union,
  SHIGURE.Banded.Loop.Native.context,
  SHIGURE.Banded.Loop.Native.context_piece,
  SHIGURE.Banded.Loop.Native.inside,
  SHIGURE.Banded.Loop.Native.smaller,
  SHIGURE.Banded.Loop.Native.restrict,
  SHIGURE.Banded.Loop.Native.restrict_hom,
  SHIGURE.Banded.Loop.Native.pull_eq
]

end SHIGURE.AxiomAudit.Part4LoopNative

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LoopNative
