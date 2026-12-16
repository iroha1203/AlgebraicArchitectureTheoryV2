import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentConditional
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentData
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentDiscrete
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentDiscreteOrders
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentExample
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentExchange
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentFull
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentLift
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentLocality
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentOrders
import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentSquareExample

/-! # Kernel audit for local conditions and evaluated descent in Theorem 10.8 -/

namespace SHIGURE.AxiomAudit.Part4EvaluatedDescent

/-- The Section 10.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.EvaluatedDescent.conditional,
  SHIGURE.EvaluatedDescent.conditional_equiv,
  SHIGURE.EvaluatedDescent.conditionalOrder,
  SHIGURE.EvaluatedDescent.restrict,
  SHIGURE.EvaluatedDescent.transported,
  SHIGURE.EvaluatedDescent.transported_hom,
  SHIGURE.EvaluatedDescent.assemble,
  SHIGURE.EvaluatedDescent.assemble_formula,
  SHIGURE.EvaluatedDescent.discrete_local,
  SHIGURE.EvaluatedDescent.subset,
  SHIGURE.EvaluatedDescent.discrete_equiv,
  SHIGURE.EvaluatedDescent.discreteOrder,
  SHIGURE.EvaluatedDescent.discreteXi,
  SHIGURE.EvaluatedDescent.discrete_record,
  SHIGURE.EvaluatedDescent.discrete_fixed,
  SHIGURE.EvaluatedDescent.effective,
  SHIGURE.EvaluatedDescent.order,
  SHIGURE.EvaluatedDescent.Example.point,
  SHIGURE.EvaluatedDescent.Example.both,
  SHIGURE.EvaluatedDescent.Example.no_erasure,
  SHIGURE.EvaluatedDescent.exchange,
  SHIGURE.EvaluatedDescent.record,
  SHIGURE.EvaluatedDescent.value,
  SHIGURE.EvaluatedDescent.commute,
  SHIGURE.EvaluatedDescent.faithful,
  SHIGURE.EvaluatedDescent.full,
  SHIGURE.EvaluatedDescent.recover,
  SHIGURE.EvaluatedDescent.recover_obj,
  SHIGURE.EvaluatedDescent.recover_localIso_hom_fst,
  SHIGURE.EvaluatedDescent.recover_localIso_hom_snd,
  SHIGURE.EvaluatedDescent.recover_localIso_inv_fst,
  SHIGURE.EvaluatedDescent.recover_localIso_inv_snd,
  SHIGURE.EvaluatedDescent.Local,
  SHIGURE.EvaluatedDescent.Local.invariant,
  SHIGURE.EvaluatedDescent.Local.recovered,
  SHIGURE.EvaluatedDescent.Local.allowed,
  SHIGURE.EvaluatedDescent.Local.effective,
  SHIGURE.EvaluatedDescent.Local.recover,
  SHIGURE.EvaluatedDescent.conditionalXi,
  SHIGURE.EvaluatedDescent.raw,
  SHIGURE.EvaluatedDescent.evaluated,
  SHIGURE.EvaluatedDescent.endpoint,
  SHIGURE.EvaluatedDescent.SquareExample.boundary,
  SHIGURE.EvaluatedDescent.SquareExample.Solution,
  SHIGURE.EvaluatedDescent.SquareExample.rename,
  SHIGURE.EvaluatedDescent.SquareExample.renamed,
  SHIGURE.EvaluatedDescent.SquareExample.locality,
  SHIGURE.EvaluatedDescent.SquareExample.natural,
  SHIGURE.EvaluatedDescent.SquareExample.rejected,
  SHIGURE.EvaluatedDescent.SquareExample.read,
  SHIGURE.EvaluatedDescent.SquareExample.contrast
]

end SHIGURE.AxiomAudit.Part4EvaluatedDescent

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4EvaluatedDescent
