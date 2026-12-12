import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedIdentityComparison
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedObservationCollapse

/-! # The two observation changes with prescribed identity comparisons

The same value is shared throughout. The theory square commutes in both
tests. The state square detects collapse of the nonzero integral state.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared.ObservationExample

open CategoryTheory SemanticChanges NativeFixedReduct
open NativeCopyingTotalConsumers.ObservationFixture (chosen)
open SheafPolynomialBasicExamples (base)

/-- Theorem 7.6 accepts the collapse recovered from its original primitive
maps, with exactly one comparison over the prescribed identities. -/
theorem collapseComparison :
    ∃! e : change _ (assemble chosen larger (recover chosen larger accepted)) ⟶
        change _ accepted, e.iso.hom.left.val = 𝟙 object.val ∧
      e.iso.hom.right.val = 𝟙 object.val := by
  exact (identityComparison_iff (totalReduct chosen larger base) data _ _).2
    ((primitiveFixedHomEquiv chosen larger object object).apply_symm_apply accepted)

/-- Theorem 7.6 rejects comparison with the unchanged state over those
same identities, despite preservation of the shared value. -/
theorem rejectsIdentityComparison :
    ¬ (∃ e : change _ accepted ⟶ change _ (𝟙 object), e.iso.hom.left.val = 𝟙 object.val ∧
      e.iso.hom.right.val = 𝟙 object.val) := by
  rintro ⟨e, left, right⟩
  exact accepted_ne_id (eq_of_identityComparison (totalReduct chosen larger base)
    data accepted (𝟙 object) e left right)

end SHIGURE.PolynomialRealizations.FixedShared.ObservationExample
