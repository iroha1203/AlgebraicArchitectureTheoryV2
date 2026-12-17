import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.StrictPairArrow
import Formal.SHIGURE.Part4.Ariadne.StrictPairCounit
import Formal.SHIGURE.Part4.Ariadne.StrictPairData
import Formal.SHIGURE.Part4.Ariadne.StrictPairEquivalence
import Formal.SHIGURE.Part4.Ariadne.StrictPairExample
import Formal.SHIGURE.Part4.Ariadne.StrictPairMap
import Formal.SHIGURE.Part4.Ariadne.StrictPairUnit

/-! # Kernel audit for scoped replacement in Theorem 11.9 -/

namespace SHIGURE.AxiomAudit.Part4StrictPair

/-- The Section 11.6 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.StrictPair.arrow,
  SHIGURE.Ariadne.StrictPair.ext,
  SHIGURE.Ariadne.StrictPair.counit,
  SHIGURE.Ariadne.StrictPair.allowed,
  SHIGURE.Ariadne.StrictPair.Pair,
  SHIGURE.Ariadne.StrictPair.view,
  SHIGURE.Ariadne.StrictPair.pairGroupoid,
  SHIGURE.Ariadne.StrictPair.left,
  SHIGURE.Ariadne.StrictPair.right,
  SHIGURE.Ariadne.StrictPair.square,
  SHIGURE.Ariadne.StrictPair.restrict,
  SHIGURE.Ariadne.StrictPair.equivalence,
  SHIGURE.Ariadne.StrictPair.allow_one,
  SHIGURE.Ariadne.StrictPair.diagonal,
  SHIGURE.Ariadne.StrictPair.labels,
  SHIGURE.Ariadne.StrictPair.changeLeft,
  SHIGURE.Ariadne.StrictPair.change_square,
  SHIGURE.Ariadne.StrictPair.map,
  SHIGURE.Ariadne.StrictPair.unitAt,
  SHIGURE.Ariadne.StrictPair.unit
]

end SHIGURE.AxiomAudit.Part4StrictPair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4StrictPair
