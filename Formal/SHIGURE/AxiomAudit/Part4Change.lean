import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ChangeAffine
import Formal.SHIGURE.Part4.Ariadne.ChangeAllLifts
import Formal.SHIGURE.Part4.Ariadne.ChangeClassification
import Formal.SHIGURE.Part4.Ariadne.ChangeDifferential
import Formal.SHIGURE.Part4.Ariadne.ChangeEquivalence
import Formal.SHIGURE.Part4.Ariadne.ChangeExample
import Formal.SHIGURE.Part4.Ariadne.ChangeFrame
import Formal.SHIGURE.Part4.Ariadne.ChangeGroupoid
import Formal.SHIGURE.Part4.Ariadne.ChangeInclusion
import Formal.SHIGURE.Part4.Ariadne.ChangeObstruction
import Formal.SHIGURE.Part4.Ariadne.ChangeObstructionExample
import Formal.SHIGURE.Part4.Ariadne.ChangeOperations
import Formal.SHIGURE.Part4.Ariadne.ChangePasting
import Formal.SHIGURE.Part4.Ariadne.ChangeReference
import Formal.SHIGURE.Part4.Ariadne.ChangeScope
import Formal.SHIGURE.Part4.Ariadne.ChangeTorsor

/-! # Kernel audit for the reference change in Theorem 11.5 -/

namespace SHIGURE.AxiomAudit.Part4Change

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Anchored,
  SHIGURE.Ariadne.AnchoredHom,
  SHIGURE.Ariadne.Frame.recenter,
  SHIGURE.Ariadne.Anchored.ext,
  SHIGURE.Ariadne.Anchored.restore,
  SHIGURE.Ariadne.Solution.anchor,
  SHIGURE.Ariadne.anchorEquiv,
  SHIGURE.Ariadne.Selection.liftDifference,
  SHIGURE.Ariadne.Selection.liftDifference_spec,
  SHIGURE.Ariadne.Selection.newLift_liftDifference,
  SHIGURE.Ariadne.Selection.newLift_injective,
  SHIGURE.Ariadne.Selection.existsUnique_newLift,
  SHIGURE.Ariadne.Selection.rebase_newLift,
  SHIGURE.Ariadne.Selection.rebase_liftDifference,
  SHIGURE.Ariadne.anchored_iff,
  SHIGURE.Ariadne.AnchoredOrbit,
  SHIGURE.Ariadne.orbitEquiv,
  SHIGURE.Ariadne.orbitEquiv_mk,
  SHIGURE.Ariadne.orbitH1,
  SHIGURE.Ariadne.orbitH1_mk,
  SHIGURE.Ariadne.anchoredAut,
  SHIGURE.Ariadne.anchoredAutH0,
  SHIGURE.Ariadne.anchoredAutH0_label,
  SHIGURE.Ariadne.Selection.rebase_T,
  SHIGURE.Ariadne.Selection.rebase_d0,
  SHIGURE.Ariadne.Selection.rebase_d1,
  SHIGURE.Ariadne.Selection.rebase_weight,
  SHIGURE.Ariadne.Selection.rebase_total,
  SHIGURE.Ariadne.Selection.rebase_d2,
  SHIGURE.Ariadne.anchorFunctor,
  SHIGURE.Ariadne.restoreFunctor,
  SHIGURE.Ariadne.anchor_restore_id,
  SHIGURE.Ariadne.restore_anchor_id,
  SHIGURE.Ariadne.anchorEquivalence,
  SHIGURE.Ariadne.anchoredEquivalence,
  SHIGURE.Ariadne.ReferenceExample.shifted_zero,
  SHIGURE.Ariadne.ReferenceExample.secondLoop,
  SHIGURE.Ariadne.ReferenceExample.shifted_moves,
  SHIGURE.Ariadne.ReferenceExample.shifted_restores,
  SHIGURE.Ariadne.Frame.rebase,
  SHIGURE.Ariadne.Frame.rebase_delta,
  SHIGURE.Ariadne.AnchoredHom.ext,
  SHIGURE.Ariadne.AnchoredHom.target_d0,
  SHIGURE.Ariadne.Anchored.groupoid,
  SHIGURE.Ariadne.AnchoredHom.id_b,
  SHIGURE.Ariadne.AnchoredHom.comp_b,
  SHIGURE.Ariadne.AnchoredHom.inv_b,
  SHIGURE.Ariadne.AnchoredHom.category_inv_b,
  SHIGURE.Ariadne.AnchoredHom.eqToHom_b,
  SHIGURE.Ariadne.Anchored.translate,
  SHIGURE.Ariadne.Anchored.translate_h,
  SHIGURE.Ariadne.Anchored.move,
  SHIGURE.Ariadne.Anchored.move_b,
  SHIGURE.Ariadne.anchoredInclusion,
  SHIGURE.Ariadne.anchored_natural,
  SHIGURE.Ariadne.anchored_inverse_natural,
  SHIGURE.Ariadne.anchored_translate_inclusion,
  SHIGURE.Ariadne.anchored_translate,
  SHIGURE.Ariadne.anchored_forward_inverse,
  SHIGURE.Ariadne.anchored_inverse_forward,
  SHIGURE.Ariadne.Layout.recentered,
  SHIGURE.Ariadne.Layout.recentered_eq,
  SHIGURE.Ariadne.Layout.anchoredCycle,
  SHIGURE.Ariadne.Layout.anchoredCycle_eq,
  SHIGURE.Ariadne.Layout.anchored_obstruction,
  SHIGURE.Ariadne.Layout.fixed_rebase,
  SHIGURE.Ariadne.Layout.relativeCycle,
  SHIGURE.Ariadne.Layout.relative_class,
  SHIGURE.Ariadne.Layout.full_class,
  SHIGURE.Ariadne.ReferenceExample.shifted_obstructed,
  SHIGURE.Ariadne.ReferenceExample.shifted_allowed,
  SHIGURE.Ariadne.anchored_coord,
  SHIGURE.Ariadne.anchored_ratio,
  SHIGURE.Ariadne.anchored_inverse_coord,
  SHIGURE.Ariadne.anchored_lift,
  SHIGURE.Ariadne.anchored_op,
  SHIGURE.Ariadne.anchored_app,
  SHIGURE.Ariadne.anchored_inverse_app,
  SHIGURE.Ariadne.Frame.rebase_suffix,
  SHIGURE.Ariadne.Frame.rebase_move,
  SHIGURE.Ariadne.Frame.rebase_paste,
  SHIGURE.Ariadne.Frame.rebase_coherent_iff,
  SHIGURE.Ariadne.Selection.rebase,
  SHIGURE.Ariadne.Selection.rebase_base,
  SHIGURE.Ariadne.Selection.rebase_path,
  SHIGURE.Ariadne.Selection.rebase_rho,
  SHIGURE.Ariadne.Selection.rebase_adjusted,
  SHIGURE.Ariadne.Selection.rebase_sub,
  SHIGURE.Ariadne.Selection.rebase_fixed,
  SHIGURE.Ariadne.Layout.rebase_C0,
  SHIGURE.Ariadne.Layout.rebase_scopedComplex,
  SHIGURE.Ariadne.anchoredTorsor,
  SHIGURE.Ariadne.orbitEquiv_vadd,
  SHIGURE.Ariadne.orbitEquiv_vsub
]

end SHIGURE.AxiomAudit.Part4Change

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Change
