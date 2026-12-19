import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.Lift
import Formal.SHIGURE.Part5.Transport.LiftExample
import Formal.SHIGURE.Part5.Transport.LiftReflection
import Formal.SHIGURE.Part5.Transport.LiftTorsor

/-! # 第15章 §15.4　反映と全持ち上げの公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Lift

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Lifting.Fiber,
  SHIGURE.Transport.Lifting.kernel,
  SHIGURE.Transport.Lifting.mem_kernel,
  SHIGURE.Transport.Lifting.restricted,
  SHIGURE.Transport.Lifting.restricted_apply,
  SHIGURE.Transport.Lifting.restricted_ker,
  SHIGURE.Transport.Lifting.Example.trivial,
  SHIGURE.Transport.Lifting.Example.preserved,
  SHIGURE.Transport.Lifting.Example.reflects,
  SHIGURE.Transport.Lifting.Example.fails,
  SHIGURE.Transport.Lifting.Example.negative,
  SHIGURE.Transport.Lifting.Example.negative_kernel,
  SHIGURE.Transport.Lifting.comap_eq_iff,
  SHIGURE.Transport.Lifting.nonempty_fiber_iff_mem_map,
  SHIGURE.Transport.Lifting.exists_restricted_eq_iff_nonempty_fiber,
  SHIGURE.Transport.Lifting.restricted_surjective_iff_map_eq,
  SHIGURE.Transport.Lifting.Fiber.rightMulAction,
  SHIGURE.Transport.Lifting.Fiber.val_smul,
  SHIGURE.Transport.Lifting.Fiber.kernelEquiv,
  SHIGURE.Transport.Lifting.Fiber.kernelEquiv_apply,
  SHIGURE.Transport.Lifting.Fiber.kernelEquiv_symm_apply,
  SHIGURE.Transport.Lifting.Fiber.existsUnique_smul_eq,
  SHIGURE.Transport.Lifting.Fiber.isCancelSMul,
  SHIGURE.Transport.Lifting.Fiber.isPretransitive,
  SHIGURE.Transport.Lifting.Fiber.eq_leftCoset,
  SHIGURE.Transport.Lifting.restricted_preimage_eq_leftCoset
]

end SHIGURE.AxiomAudit.Part5Lift

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Lift
