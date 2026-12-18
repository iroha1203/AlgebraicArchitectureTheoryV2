import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopAutomorphism
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopConjugation
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopDiagramTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopDomain
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopFour
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopLocal
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopPermutation
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopPresheaf
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopSheaf
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopTriangle
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopVertex

/-! # Kernel audit for the nonabelian identities of Proposition 12.18 -/

namespace SHIGURE.AxiomAudit.Part4LoopTransport

/-- The Proposition 12.18 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Banded.Loop.transport,
  SHIGURE.Banded.Loop.transport_hom,
  SHIGURE.Banded.Loop.defect,
  SHIGURE.Banded.Loop.defect_hom,
  SHIGURE.Banded.Loop.defect_one,
  SHIGURE.Banded.Loop.mul_hom,
  SHIGURE.Banded.Loop.inverse_hom,
  SHIGURE.Banded.Loop.conjugation,
  SHIGURE.Banded.Loop.Test.permutations,
  SHIGURE.Banded.Loop.Test.exampleSheaf,
  SHIGURE.Banded.Loop.Test.swaps,
  SHIGURE.Banded.Loop.Test.nontrivial,
  SHIGURE.Banded.Loop.Test.strict_restriction,
  SHIGURE.Banded.Loop.Within,
  SHIGURE.Banded.Loop.system,
  SHIGURE.Banded.Loop.restrict,
  SHIGURE.Banded.Loop.restrict_hom,
  SHIGURE.Banded.Loop.four,
  SHIGURE.Banded.Loop.changed,
  SHIGURE.Banded.Loop.Local,
  SHIGURE.Banded.Loop.Local.arrows,
  SHIGURE.Banded.Loop.restrict_transport,
  SHIGURE.Banded.Loop.restrict_defect,
  SHIGURE.Banded.Loop.conjugate,
  SHIGURE.Banded.Loop.Test.base,
  SHIGURE.Banded.Loop.Test.first,
  SHIGURE.Banded.Loop.Test.second,
  SHIGURE.Banded.Loop.Test.different,
  SHIGURE.Banded.Loop.Test.order,
  SHIGURE.Banded.Loop.Test.moves,
  SHIGURE.Banded.Loop.Local.restriction,
  SHIGURE.Banded.Loop.Local.groups,
  SHIGURE.Banded.Loop.Local.forgetIso,
  SHIGURE.Banded.Loop.Local.sheaf,
  SHIGURE.Banded.Loop.Local.automorphisms,
  SHIGURE.Banded.Loop.around,
  SHIGURE.Banded.Loop.cut_around,
  SHIGURE.Banded.Loop.two_paths,
  SHIGURE.Banded.Loop.four_paths,
  SHIGURE.Banded.Loop.reframe,
  SHIGURE.Banded.Loop.reframe_defect,
  SHIGURE.Banded.Loop.difference,
  SHIGURE.Banded.Loop.recover,
  SHIGURE.Banded.Loop.unique
]

end SHIGURE.AxiomAudit.Part4LoopTransport

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LoopTransport
