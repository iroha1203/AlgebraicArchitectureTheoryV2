import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalAugmentation
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalFreeProjective
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHom
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomBase
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomCocycle
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomRows
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomSigns
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomSupport
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalHomTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalOriginPull
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPullBasis
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPullIso
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPullMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPullTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalResolution
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalResolutionClass
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalResolutionSignTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalSignedExact
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalTransport

/-! # Kernel audit for the derived pullback and the extension cocycle in Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolPull

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Universal.Resolution.augment,
  SHIGURE.Universal.Resolution.augment_e,
  SHIGURE.Universal.freeBasis,
  SHIGURE.Universal.freeBasis_apply,
  SHIGURE.Universal.K_projective,
  SHIGURE.Universal.K_model,
  SHIGURE.Universal.ProductHom.dual,
  SHIGURE.Universal.ProductHom.entries,
  SHIGURE.Universal.ProductHom.entries_apply,
  SHIGURE.Universal.ProductHom.changes,
  SHIGURE.Universal.ProductHom.relations,
  SHIGURE.Universal.ProductHom.changes_single,
  SHIGURE.Universal.ProductHom.relations_single,
  SHIGURE.Universal.ProductHom.comparison,
  SHIGURE.Universal.ProductHom.representative,
  SHIGURE.Universal.ProductHom.comparison_apply,
  SHIGURE.Universal.ProductHom.cochain,
  SHIGURE.Universal.ProductHom.cochain_apply,
  SHIGURE.Universal.ProductHom.closed,
  SHIGURE.Universal.ProductHom.mapped,
  SHIGURE.Universal.ProductHom.on_class,
  SHIGURE.Universal.ProductHom.zeroIso,
  SHIGURE.Universal.ProductHom.oneIso,
  SHIGURE.Universal.ProductHom.square,
  SHIGURE.Universal.ProductHom.atDegree,
  SHIGURE.Universal.ProductHom.iso,
  SHIGURE.Universal.ProductHom.iso_hom_f_zero,
  SHIGURE.Universal.ProductHom.iso_hom_f_one,
  SHIGURE.Universal.ProductHom.differential,
  SHIGURE.Universal.ProductHom.model,
  SHIGURE.Universal.ProductHom.outside,
  SHIGURE.Universal.ProductHom.rowsMap,
  SHIGURE.Universal.ProductHom.absent_row,
  SHIGURE.Universal.ProductHom.signed,
  SHIGURE.Universal.ProductHom.positive,
  SHIGURE.Universal.Pull.extend,
  SHIGURE.Universal.Pull.derived,
  SHIGURE.Universal.Pull.representatives,
  SHIGURE.Universal.Pull.pullback,
  SHIGURE.Universal.Pull.pullbackIso,
  SHIGURE.Universal.Pull.base,
  SHIGURE.Universal.Pull.identify,
  SHIGURE.Universal.Pull.identify_apply,
  SHIGURE.Universal.Pull.signed,
  SHIGURE.Universal.Pull.iso,
  SHIGURE.Universal.Pull.iso_hom_f_minus_one,
  SHIGURE.Universal.Pull.iso_hom_f_zero,
  SHIGURE.Universal.Pull.square,
  SHIGURE.Universal.Pull.additive,
  SHIGURE.Universal.Pull.model,
  SHIGURE.Universal.Pull.source,
  SHIGURE.Universal.Pull.target,
  SHIGURE.Universal.Pull.commutes,
  SHIGURE.Universal.Pull.Test.at_origin,
  SHIGURE.Universal.Pull.Test.not_negative,
  SHIGURE.Universal.Resolution.complex,
  SHIGURE.Universal.Resolution.source,
  SHIGURE.Universal.Resolution.target,
  SHIGURE.Universal.Resolution.square,
  SHIGURE.Universal.Resolution.iso,
  SHIGURE.Universal.Resolution.relation_map,
  SHIGURE.Universal.Resolution.change_map,
  SHIGURE.Universal.Resolution.transported,
  SHIGURE.Universal.Resolution.same_cochain,
  SHIGURE.Universal.Resolution.extension_class,
  SHIGURE.Universal.Resolution.full_class,
  SHIGURE.Universal.Resolution.initial,
  SHIGURE.Universal.Resolution.not_positive,
  SHIGURE.Universal.Resolution.augment_inv,
  SHIGURE.Universal.Resolution.augment_surjective,
  SHIGURE.Universal.Resolution.augment_exact,
  SHIGURE.Universal.Resolution.functional,
  SHIGURE.Universal.Resolution.precompose,
  SHIGURE.Universal.Resolution.cocycle,
  SHIGURE.Universal.Resolution.unchanged
]

end SHIGURE.AxiomAudit.Part4ProtocolPull

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolPull
