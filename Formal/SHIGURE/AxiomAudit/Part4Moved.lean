import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.MovedComparison
import Formal.SHIGURE.Part4.Ariadne.MovedCompletion
import Formal.SHIGURE.Part4.Ariadne.MovedConjugation
import Formal.SHIGURE.Part4.Ariadne.MovedConstruction
import Formal.SHIGURE.Part4.Ariadne.MovedData
import Formal.SHIGURE.Part4.Ariadne.MovedEquivalence
import Formal.SHIGURE.Part4.Ariadne.MovedExample
import Formal.SHIGURE.Part4.Ariadne.MovedGroupoid
import Formal.SHIGURE.Part4.Ariadne.MovedRecovery
import Formal.SHIGURE.Part4.Ariadne.MovedVertical

/-! # Kernel audit for recorded changes of diagram in Proposition 11.5a -/

namespace SHIGURE.AxiomAudit.Part4Moved

/-- The Section 11.2 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Moved.recoverBeta,
  SHIGURE.Ariadne.Moved.recoverBeta_iso,
  SHIGURE.Ariadne.Moved.fromCompletion,
  SHIGURE.Ariadne.Moved.completionHomEquiv,
  SHIGURE.Ariadne.Moved.completion_faithful,
  SHIGURE.Ariadne.Moved.identification,
  SHIGURE.Ariadne.Moved.identification_app,
  SHIGURE.Ariadne.Moved.completion,
  SHIGURE.Ariadne.Moved.fixed_square,
  SHIGURE.Ariadne.Moved.completionFunctor,
  SHIGURE.Ariadne.Moved.theta,
  SHIGURE.Ariadne.Moved.arrow_theta,
  SHIGURE.Ariadne.Moved.map_conjugation,
  SHIGURE.Ariadne.Moved.conjugation,
  SHIGURE.Ariadne.Moved.fixed,
  SHIGURE.Ariadne.Moved.forbidden,
  SHIGURE.Ariadne.Moved.comparison,
  SHIGURE.Ariadne.Repair.moved_equation,
  SHIGURE.Ariadne.Repair.movedDiagram,
  SHIGURE.Ariadne.Repair.moved_edge,
  SHIGURE.Ariadne.Repair.moveIso,
  SHIGURE.Ariadne.Repair.moveRecord,
  SHIGURE.Ariadne.Repair.moveRecord_app,
  SHIGURE.Ariadne.Moved,
  SHIGURE.Ariadne.MovedHom,
  SHIGURE.Ariadne.Repair.record,
  SHIGURE.Ariadne.Reident.record,
  SHIGURE.Ariadne.recordFunctor,
  SHIGURE.Ariadne.originalFunctor,
  SHIGURE.Ariadne.record_original_id,
  SHIGURE.Ariadne.Moved.restore,
  SHIGURE.Ariadne.originalRecordIso,
  SHIGURE.Ariadne.recordEquivalence,
  SHIGURE.Ariadne.record_counit_gamma,
  SHIGURE.Ariadne.record_counit_beta,
  SHIGURE.Ariadne.record_app,
  SHIGURE.Ariadne.ReferenceExample.has_record,
  SHIGURE.Ariadne.ReferenceExample.no_record,
  SHIGURE.Ariadne.ReferenceExample.loopRecord,
  SHIGURE.Ariadne.ReferenceExample.loopRecord_ne,
  SHIGURE.Ariadne.Reident.rigid_id_iso,
  SHIGURE.Ariadne.Reident.rigid_comp_iso,
  SHIGURE.Ariadne.Reident.rigid_inv_iso,
  SHIGURE.Ariadne.MovedHom.ext,
  SHIGURE.Ariadne.Moved.groupoid,
  SHIGURE.Ariadne.MovedHom.id_beta,
  SHIGURE.Ariadne.MovedHom.id_gamma,
  SHIGURE.Ariadne.MovedHom.comp_beta,
  SHIGURE.Ariadne.MovedHom.comp_gamma,
  SHIGURE.Ariadne.MovedHom.inv_beta,
  SHIGURE.Ariadne.MovedHom.inv_gamma,
  SHIGURE.Ariadne.MovedHom.category_inv_beta,
  SHIGURE.Ariadne.MovedHom.category_inv_gamma,
  SHIGURE.Ariadne.MovedHom.gamma_eq,
  SHIGURE.Ariadne.MovedHom.beta_eq,
  SHIGURE.Ariadne.MovedHom.beta_app,
  SHIGURE.Ariadne.MovedHom.ext_gamma,
  SHIGURE.Ariadne.MovedHom.fromBeta,
  SHIGURE.Ariadne.MovedHom.betaEquiv,
  SHIGURE.Ariadne.Moved.gamma_vertical,
  SHIGURE.Ariadne.Moved.returned,
  SHIGURE.Ariadne.Moved.returned_app,
  SHIGURE.Ariadne.Moved.returned_fixed,
  SHIGURE.Ariadne.Moved.strictIso
]

end SHIGURE.AxiomAudit.Part4Moved

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Moved
