import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorBijective
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorFamily
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorLoop
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorPath
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorRho
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorTransport

/-! # Kernel audit for the reference operations of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionFactor

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.bijective,
  SHIGURE.Ariadne.Subdivision.Factor,
  SHIGURE.Ariadne.Subdivision.Factor.comm,
  SHIGURE.Ariadne.Subdivision.identity_middle,
  SHIGURE.Ariadne.Subdivision.wrong_factors,
  SHIGURE.Ariadne.Subdivision.Factor.objects,
  SHIGURE.Ariadne.Subdivision.Factor.original,
  SHIGURE.Ariadne.Subdivision.Factor.lift,
  SHIGURE.Ariadne.Subdivision.Factor.selection,
  SHIGURE.Ariadne.Subdivision.Factor.core_keep,
  SHIGURE.Ariadne.Subdivision.Factor.base_keep,
  SHIGURE.Ariadne.Subdivision.Factor.base_first,
  SHIGURE.Ariadne.Subdivision.Factor.base_second,
  SHIGURE.Ariadne.Subdivision.unitFactor,
  SHIGURE.Ariadne.Subdivision.unitFactor_right,
  SHIGURE.Ariadne.Subdivision.Loop.iso,
  SHIGURE.Ariadne.Subdivision.Loop.bij,
  SHIGURE.Ariadne.Subdivision.Loop.split,
  SHIGURE.Ariadne.Subdivision.Loop.nontrivial,
  SHIGURE.Ariadne.Subdivision.Factor.word_eq,
  SHIGURE.Ariadne.Subdivision.Factor.path_eq,
  SHIGURE.Ariadne.Subdivision.Factor.rho_eq,
  SHIGURE.Ariadne.Subdivision.Factor.rho_keep,
  SHIGURE.Ariadne.Subdivision.Factor.rho_pair,
  SHIGURE.Ariadne.Subdivision.edge_vertical,
  SHIGURE.Ariadne.Subdivision.edge_bijective_iff,
  SHIGURE.Ariadne.Subdivision.id_transport,
  SHIGURE.Ariadne.Subdivision.Factor.composite
]

end SHIGURE.AxiomAudit.Part4SubdivisionFactor

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionFactor
