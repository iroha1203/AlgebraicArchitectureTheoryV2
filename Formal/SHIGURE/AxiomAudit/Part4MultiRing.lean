import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiArithmetic
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiData
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiExt
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiIso
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLift
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPack
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPair
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTop
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTriple
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiVariables

/-! # Kernel audit for the independent square-zero parameters of Setting 12.15 -/

namespace SHIGURE.AxiomAudit.Part4MultiRing

/-- The Setting 12.15 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Mixed.pack₂_add,
  SHIGURE.Mixed.pack₃_add,
  SHIGURE.Mixed.pair_constant,
  SHIGURE.Mixed.triple_constant,
  SHIGURE.Mixed.pack₂_mul,
  SHIGURE.Mixed.pack₃_mul,
  SHIGURE.Mixed.Pair,
  SHIGURE.Mixed.Triple,
  SHIGURE.Mixed.pairRing,
  SHIGURE.Mixed.tripleRing,
  SHIGURE.Mixed.two,
  SHIGURE.Mixed.three,
  SHIGURE.Mixed.inl_square,
  SHIGURE.Mixed.two_square,
  SHIGURE.Mixed.three_square,
  SHIGURE.Mixed.parameters_ext,
  SHIGURE.Mixed.identify,
  SHIGURE.Mixed.pairIso,
  SHIGURE.Mixed.tripleIso,
  SHIGURE.Mixed.pairIso_apply,
  SHIGURE.Mixed.tripleIso_apply,
  SHIGURE.Mixed.pairAlgebra,
  SHIGURE.Mixed.tripleAlgebra,
  SHIGURE.Mixed.step,
  SHIGURE.Mixed.step_inl,
  SHIGURE.Mixed.step_eps,
  SHIGURE.Mixed.step_ext,
  SHIGURE.Mixed.pack₂,
  SHIGURE.Mixed.pack₃,
  SHIGURE.Mixed.pair_cases,
  SHIGURE.Mixed.triple_cases,
  SHIGURE.Mixed.pack₂_eq,
  SHIGURE.Mixed.pack₃_eq,
  SHIGURE.Mixed.pairLift,
  SHIGURE.Mixed.pairLift_apply,
  SHIGURE.Mixed.pair_ext,
  SHIGURE.Mixed.Test.parameter_add_sq_eq_zero_and_mul_ne_zero,
  SHIGURE.Mixed.two_product,
  SHIGURE.Mixed.three_product,
  SHIGURE.Mixed.two_ne,
  SHIGURE.Mixed.three_ne,
  SHIGURE.Mixed.tripleLift,
  SHIGURE.Mixed.tripleLift_apply,
  SHIGURE.Mixed.triple_ext,
  SHIGURE.Mixed.powers,
  SHIGURE.Mixed.Variables,
  SHIGURE.Mixed.parameter,
  SHIGURE.Mixed.square,
  SHIGURE.Mixed.assign,
  SHIGURE.Mixed.assign_parameter
]

end SHIGURE.AxiomAudit.Part4MultiRing

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MultiRing
