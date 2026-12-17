import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.BandAssoc
import Formal.SHIGURE.Part4.DeformationsObstructions.BandClass
import Formal.SHIGURE.Part4.DeformationsObstructions.BandClosed
import Formal.SHIGURE.Part4.DeformationsObstructions.BandEffective
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleClass
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleEffective
import Formal.SHIGURE.Part4.DeformationsObstructions.BandGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.BandIdentification
import Formal.SHIGURE.Part4.DeformationsObstructions.BandKill
import Formal.SHIGURE.Part4.DeformationsObstructions.BandMissing
import Formal.SHIGURE.Part4.DeformationsObstructions.BandTrivialize

/-! # Kernel audit for the obstruction to effective gluing in Proposition 12.7 -/

namespace SHIGURE.AxiomAudit.Part4BandGlobal

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Banded.Transitions.quadruple,
  SHIGURE.Banded.Transitions.marked,
  SHIGURE.Banded.Transitions.obstruction,
  SHIGURE.Banded.Transitions.invariant,
  SHIGURE.Banded.Transitions.independent,
  SHIGURE.Banded.Transitions.on_quadruple,
  SHIGURE.Banded.Transitions.cocycle,
  SHIGURE.Banded.Realized,
  SHIGURE.Banded.Effective,
  SHIGURE.Banded.Identification.coherent,
  SHIGURE.Banded.Realized.coherent,
  SHIGURE.Banded.Test.realized_zero,
  SHIGURE.Banded.Test.unrealized,
  SHIGURE.Banded.Test.vanishes,
  SHIGURE.Banded.Test.changed,
  SHIGURE.Banded.Test.effective,
  SHIGURE.Banded.Transitions.correction,
  SHIGURE.Banded.Transitions.correct,
  SHIGURE.Banded.Transitions.global_iff,
  SHIGURE.Banded.Transitions.identified_iff,
  SHIGURE.Banded.Identification,
  SHIGURE.Banded.Identification.read,
  SHIGURE.Banded.Identification.induced,
  SHIGURE.Banded.Identification.induced_apply,
  SHIGURE.Banded.Identification.cut_read,
  SHIGURE.Banded.Identification.link_induced,
  SHIGURE.Banded.Transitions.rectify,
  SHIGURE.Banded.Test.separate,
  SHIGURE.Banded.Test.missing,
  SHIGURE.Banded.Test.trivialArrows,
  SHIGURE.Banded.Test.trivial_coherent,
  SHIGURE.Banded.Test.ineffective,
  SHIGURE.Banded.Test.based,
  SHIGURE.Banded.Test.based_read
]

end SHIGURE.AxiomAudit.Part4BandGlobal

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4BandGlobal
