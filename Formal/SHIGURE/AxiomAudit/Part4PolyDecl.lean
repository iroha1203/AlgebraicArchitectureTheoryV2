import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclChange
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclExample
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclField
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclRank
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclRecovery
import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclRules

/-! # Kernel audit for polynomial declaration descent in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4PolyDecl

/-- The Section 10.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.PolyDecl.Bounded.transport,
  SHIGURE.PolyDecl.Bounded.transport_app,
  SHIGURE.PolyDecl.Bounded.square_transport_hom,
  SHIGURE.PolyDecl.Bounded.square_transport_inv,
  SHIGURE.PolyDecl.inputs_finiteLocallyFree,
  SHIGURE.PolyDecl.polynomialChange,
  SHIGURE.PolyDecl.Example.quadratic,
  SHIGURE.PolyDecl.Example.zero_linear,
  SHIGURE.PolyDecl.Example.vanish,
  SHIGURE.PolyDecl.Example.degree_contrast,
  SHIGURE.PolyDecl.Example.contrast,
  SHIGURE.PolyDecl.Bundle,
  SHIGURE.PolyDecl.Bounded,
  SHIGURE.PolyDecl.Square,
  SHIGURE.PolyDecl.Square.identity,
  SHIGURE.PolyDecl.Square.compose,
  SHIGURE.PolyDecl.square_id_iff,
  SHIGURE.PolyDecl.inputs,
  SHIGURE.PolyDecl.output,
  SHIGURE.PolyDecl.polynomial,
  SHIGURE.PolyDecl.RankValue,
  SHIGURE.PolyDecl.rank,
  SHIGURE.PolyDecl.nonempty_rank_iff,
  SHIGURE.PolyDecl.rankValueSubsingleton,
  SHIGURE.PolyDecl.rankChange,
  SHIGURE.PolyDecl.Example.presentation,
  SHIGURE.PolyDecl.Example.noRelations,
  SHIGURE.PolyDecl.Example.noPartial,
  SHIGURE.PolyDecl.Example.states,
  SHIGURE.PolyDecl.Example.rank_contrast,
  SHIGURE.PolyDecl.Example.fields,
  SHIGURE.PolyDecl.Example.data,
  SHIGURE.PolyDecl.Example.collapse,
  SHIGURE.PolyDecl.Example.recovered,
  SHIGURE.PolyDecl.rules,
  SHIGURE.PolyDecl.transport,
  SHIGURE.PolyDecl.isEquivalence
]

end SHIGURE.AxiomAudit.Part4PolyDecl

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PolyDecl
