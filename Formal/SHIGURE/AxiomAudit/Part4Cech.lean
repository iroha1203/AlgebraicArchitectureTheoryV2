import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverCoefficients
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverData
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverFaces
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverFinite
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverTest
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffClass
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffComplex
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffData
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffLow
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffMap
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffSigns
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffSquare
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffTest
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftClass
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftData
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftDifference
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftMatching
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftRestrict
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftTest
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftTranslate
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftTriple

/-! # Kernel audit for the ordered cover and first obstruction of Theorem 12.5 -/

namespace SHIGURE.AxiomAudit.Part4Cech

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Cech.Coeff,
  SHIGURE.Cech.sections,
  SHIGURE.Cech.res,
  SHIGURE.Cech.res_self,
  SHIGURE.Cech.res_res,
  SHIGURE.Cech.Cochains,
  SHIGURE.Cech.component,
  SHIGURE.Cech.whole,
  SHIGURE.Cech.Region,
  SHIGURE.Cech.piece,
  SHIGURE.Cech.Simplex,
  SHIGURE.Cech.overlap,
  SHIGURE.Cech.mem_overlap,
  SHIGURE.Cech.overlap_le,
  SHIGURE.Cech.subset_whole,
  SHIGURE.Cech.face,
  SHIGURE.Cech.face_le,
  SHIGURE.Cech.face_face,
  SHIGURE.Cech.finiteRegion,
  SHIGURE.Cech.finiteSimplex,
  SHIGURE.Cech.isEmpty_simplex_of_card_le,
  SHIGURE.Cech.exists_overlap_eq,
  SHIGURE.Cech.Test.disjoint,
  SHIGURE.Cech.Test.empty,
  SHIGURE.Cech.Test.repeated,
  SHIGURE.Cech.point,
  SHIGURE.Cech.overlap_vertex,
  SHIGURE.Cech.exists_vertex,
  SHIGURE.Cech.pair,
  SHIGURE.Cech.pair_zero,
  SHIGURE.Cech.pair_one,
  SHIGURE.Cech.closed,
  SHIGURE.Cech.classOf_map,
  SHIGURE.Cech.compareIso,
  SHIGURE.Cech.cohomologyIso,
  SHIGURE.Cech.complex,
  SHIGURE.Cech.complex_d,
  SHIGURE.Cech.H,
  SHIGURE.Cech.cycles,
  SHIGURE.Cech.cycles_val,
  SHIGURE.Cech.classOf,
  SHIGURE.Cech.classOf_surjective,
  SHIGURE.Cech.classOf_zero,
  SHIGURE.Cech.delta,
  SHIGURE.Cech.delta_apply,
  SHIGURE.Cech.atFace,
  SHIGURE.Cech.atFace_eq,
  SHIGURE.Cech.delta_zero,
  SHIGURE.Cech.delta_one,
  SHIGURE.Cech.delta_two,
  SHIGURE.Cech.act,
  SHIGURE.Cech.component_act,
  SHIGURE.Cech.delta_act,
  SHIGURE.Cech.comparison,
  SHIGURE.Cech.exchange,
  SHIGURE.Cech.exchange_involutive,
  SHIGURE.Cech.exchange_ne,
  SHIGURE.Cech.exchange_sign,
  SHIGURE.Cech.cancel_faces,
  SHIGURE.Cech.expand,
  SHIGURE.Cech.twice,
  SHIGURE.Cech.Test.repeatedCover,
  SHIGURE.Cech.Test.integers,
  SHIGURE.Cech.Test.choices,
  SHIGURE.Cech.Test.difference,
  SHIGURE.Cech.Test.wrong_sign,
  SHIGURE.Cech.Lifts.marked,
  SHIGURE.Cech.Lifts.obstruction,
  SHIGURE.Cech.Lifts.independent,
  SHIGURE.Cech.Lifts.specified,
  SHIGURE.Cech.Lifts.compute,
  SHIGURE.Cech.Lifts,
  SHIGURE.Cech.Lifts.fiber,
  SHIGURE.Cech.Lifts.restrict,
  SHIGURE.Cech.Lifts.Choices,
  SHIGURE.Cech.Lifts.endValue,
  SHIGURE.Cech.Lifts.difference,
  SHIGURE.Cech.Lifts.difference_apply,
  SHIGURE.Cech.Lifts.unique,
  SHIGURE.Cech.Lifts.endpoint,
  SHIGURE.Cech.Lifts.restrict_matches,
  SHIGURE.Cech.Lifts.matching,
  SHIGURE.Cech.Lifts.specified_zero,
  SHIGURE.Cech.Lifts.unique_global,
  SHIGURE.Cech.Lifts.Matches,
  SHIGURE.Cech.Lifts.matches_iff,
  SHIGURE.Cech.Lifts.matching_iff,
  SHIGURE.Cech.Lifts.emptyLift,
  SHIGURE.Cech.Lifts.restrict_restrict,
  SHIGURE.Cech.Lifts.restrict_sub,
  SHIGURE.Cech.Lifts.choose,
  SHIGURE.Cech.Test.integerLifts,
  SHIGURE.Cech.Test.globalValue,
  SHIGURE.Cech.Test.glueMap,
  SHIGURE.Cech.Test.incompatible,
  SHIGURE.Cech.Test.strict,
  SHIGURE.Cech.Test.corrected,
  SHIGURE.Cech.Lifts.translate,
  SHIGURE.Cech.Lifts.exists_translate,
  SHIGURE.Cech.Lifts.end_translate,
  SHIGURE.Cech.Lifts.difference_translate,
  SHIGURE.Cech.Lifts.on_triple,
  SHIGURE.Cech.Lifts.triangle,
  SHIGURE.Cech.Lifts.cocycle
]

end SHIGURE.AxiomAudit.Part4Cech

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Cech
