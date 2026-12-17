import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.AffineLawCoherence
import Formal.SHIGURE.Part4.Ariadne.AffineLawDefect
import Formal.SHIGURE.Part4.Ariadne.AffineLawExample
import Formal.SHIGURE.Part4.Ariadne.AffineLawFixed
import Formal.SHIGURE.Part4.Ariadne.AffineLawFrame
import Formal.SHIGURE.Part4.Ariadne.AffineLawPath
import Formal.SHIGURE.Part4.Ariadne.AffineLawReident
import Formal.SHIGURE.Part4.Ariadne.AffineLawRepair
import Formal.SHIGURE.Part4.Ariadne.AffineTowerCentral
import Formal.SHIGURE.Part4.Ariadne.AffineTowerCompose
import Formal.SHIGURE.Part4.Ariadne.AffineTowerData
import Formal.SHIGURE.Part4.Ariadne.AffineTowerExample
import Formal.SHIGURE.Part4.Ariadne.AffineTowerKernel
import Formal.SHIGURE.Part4.Ariadne.AffineTowerSelection
import Formal.SHIGURE.Part4.Ariadne.AffineTowerSpace
import Formal.SHIGURE.Part4.Ariadne.AffineTowerTransport

/-! # Kernel audit for affine operations and comparisons in Theorem 11.13 -/

namespace SHIGURE.AxiomAudit.Part4AffineTower

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.AffineTower.paste_apply_iff_coherent,
  SHIGURE.Ariadne.AffineTower.paste_apply_iff_closed,
  SHIGURE.Ariadne.AffineTower.delta,
  SHIGURE.Ariadne.AffineTower.Sample.loops,
  SHIGURE.Ariadne.AffineTower.Sample.same,
  SHIGURE.Ariadne.AffineTower.Sample.law,
  SHIGURE.Ariadne.AffineTower.fixed_iff,
  SHIGURE.Ariadne.AffineTower.frame,
  SHIGURE.Ariadne.AffineTower.compare,
  SHIGURE.Ariadne.AffineTower.operations,
  SHIGURE.Ariadne.AffineTower.word,
  SHIGURE.Ariadne.AffineTower.word_nil,
  SHIGURE.Ariadne.AffineTower.word_cons,
  SHIGURE.Ariadne.AffineTower.original_path,
  SHIGURE.Ariadne.AffineTower.reference_path,
  SHIGURE.Ariadne.AffineTower.transport,
  SHIGURE.Ariadne.AffineTower.reident_action,
  SHIGURE.Ariadne.AffineTower.reident_square,
  SHIGURE.Ariadne.AffineTower.reident_ext,
  SHIGURE.Ariadne.AffineTower.existsUnique_reident_iff,
  SHIGURE.Ariadne.AffineTower.adjusted_apply,
  SHIGURE.Ariadne.AffineTower.repair_apply,
  SHIGURE.Ariadne.AffineTower.repair_coord,
  SHIGURE.Ariadne.AffineTower.move,
  SHIGURE.Ariadne.AffineTower.conjugate_shift,
  SHIGURE.Ariadne.AffineTower.centralizes_iff,
  SHIGURE.Ariadne.AffineTower.centralizes_kernel_iff,
  SHIGURE.Ariadne.AffineTower.mul_components,
  SHIGURE.Ariadne.AffineTower.inv_components,
  SHIGURE.Ariadne.AffineTower.factor_iff,
  SHIGURE.Ariadne.AffineTower.unique_factor_over,
  SHIGURE.Ariadne.AffineTower.linear,
  SHIGURE.Ariadne.AffineTower.terminal,
  SHIGURE.Ariadne.AffineTower.point,
  SHIGURE.Ariadne.AffineTower.linear_map,
  SHIGURE.Ariadne.AffineTower.onto,
  SHIGURE.Ariadne.AffineTower.upper,
  SHIGURE.Ariadne.AffineTower.arrow_upper,
  SHIGURE.Ariadne.AffineTower.shift,
  SHIGURE.Ariadne.AffineTower.shift_linear,
  SHIGURE.Ariadne.AffineTower.shift_apply,
  SHIGURE.Ariadne.AffineTower.translate,
  SHIGURE.Ariadne.AffineTower.arrow_translate,
  SHIGURE.Ariadne.AffineTower.test,
  SHIGURE.Ariadne.AffineTower.evaluate,
  SHIGURE.Ariadne.AffineTower.linear_one,
  SHIGURE.Ariadne.AffineTower.vector,
  SHIGURE.Ariadne.AffineTower.vector_translate,
  SHIGURE.Ariadne.AffineTower.translate_vector,
  SHIGURE.Ariadne.AffineTower.kernel,
  SHIGURE.Ariadne.AffineTower.comm,
  SHIGURE.Ariadne.AffineTower.selection,
  SHIGURE.Ariadne.AffineTower.original,
  SHIGURE.Ariadne.AffineTower.lift,
  SHIGURE.Ariadne.AffineTower.core,
  SHIGURE.Ariadne.AffineTower.base,
  SHIGURE.Ariadne.AffineTower.label,
  SHIGURE.Ariadne.AffineTower.label_apply,
  SHIGURE.Ariadne.AffineTower.action,
  SHIGURE.Ariadne.AffineTower.action_symm,
  SHIGURE.Ariadne.AffineTower.scalars,
  SHIGURE.Ariadne.AffineTower.line,
  SHIGURE.Ariadne.AffineTower.finite,
  SHIGURE.Ariadne.AffineTower.edge,
  SHIGURE.Ariadne.AffineTower.bijective,
  SHIGURE.Ariadne.AffineTower.scalar
]

end SHIGURE.AxiomAudit.Part4AffineTower

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4AffineTower
