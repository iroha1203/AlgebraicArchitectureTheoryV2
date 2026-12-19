import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.AddApplication
import Formal.SHIGURE.Part5.Diagnostics.AddCells
import Formal.SHIGURE.Part5.Diagnostics.AddChain
import Formal.SHIGURE.Part5.Diagnostics.AddInverseTest
import Formal.SHIGURE.Part5.Diagnostics.AddPattern
import Formal.SHIGURE.Part5.Diagnostics.AddRecover
import Formal.SHIGURE.Part5.Diagnostics.AddRename
import Formal.SHIGURE.Part5.Diagnostics.AddStrong
import Formal.SHIGURE.Part5.Diagnostics.AddSupported
import Formal.SHIGURE.Part5.Diagnostics.AddTest
import Formal.SHIGURE.Part5.Diagnostics.DeformChain
import Formal.SHIGURE.Part5.Diagnostics.DeformComp
import Formal.SHIGURE.Part5.Diagnostics.DeformCompose
import Formal.SHIGURE.Part5.Diagnostics.DeformCut
import Formal.SHIGURE.Part5.Diagnostics.DeformDual
import Formal.SHIGURE.Part5.Diagnostics.DeformHomotopy
import Formal.SHIGURE.Part5.Diagnostics.DeformNatural
import Formal.SHIGURE.Part5.Diagnostics.DeformRename
import Formal.SHIGURE.Part5.Diagnostics.DeformRestrict
import Formal.SHIGURE.Part5.Diagnostics.DeformSupport
import Formal.SHIGURE.Part5.Diagnostics.DeformSupportTest
import Formal.SHIGURE.Part5.Diagnostics.DeformTest
import Formal.SHIGURE.Part5.Diagnostics.RenameChain
import Formal.SHIGURE.Part5.Diagnostics.RenameTest

/-! # 定理16.22 の支持制限と三角形追加の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Addition

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Deformation.Addition.visible,
  SHIGURE.Diagnostic.Deformation.Addition.visibleEquiv,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.strong,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.strong_supported,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.visible,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.visibleEquiv,
  SHIGURE.Diagnostic.Deformation.Addition.cells,
  SHIGURE.Diagnostic.Deformation.Addition.incidence,
  SHIGURE.Diagnostic.Deformation.Addition.old_ends,
  SHIGURE.Diagnostic.Deformation.Addition.old_sides,
  SHIGURE.Diagnostic.Deformation.Addition.support,
  SHIGURE.Diagnostic.Deformation.Addition.support_eq,
  SHIGURE.Diagnostic.Deformation.Addition.mono,
  SHIGURE.Diagnostic.Deformation.Addition.r,
  SHIGURE.Diagnostic.Deformation.Addition.r_v,
  SHIGURE.Diagnostic.Deformation.Addition.r_e,
  SHIGURE.Diagnostic.Deformation.Addition.r_f,
  SHIGURE.Diagnostic.Deformation.Addition.s,
  SHIGURE.Diagnostic.Deformation.Addition.s_v,
  SHIGURE.Diagnostic.Deformation.Addition.s_e,
  SHIGURE.Diagnostic.Deformation.Addition.s_f,
  SHIGURE.Diagnostic.Deformation.Addition.no_sparse_pattern,
  SHIGURE.Diagnostic.Deformation.Addition.sparse_pattern,
  SHIGURE.Diagnostic.Deformation.Addition.sparse_stays,
  SHIGURE.Diagnostic.Deformation.Addition.sparse_supported,
  SHIGURE.Diagnostic.Deformation.Addition.sparse_chain_fails,
  SHIGURE.Diagnostic.Deformation.Addition.sparse_strong_fails,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.ends,
  SHIGURE.Diagnostic.Deformation.Addition.pattern,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.Stays,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.ends_stay,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.side_stays,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.old,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.retained,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.retained_val,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.oldSupport,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.old_mono,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.rename,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.rename_new,
  SHIGURE.Diagnostic.Deformation.Addition.Pattern.rename_old,
  SHIGURE.Diagnostic.Deformation.Addition.h₀,
  SHIGURE.Diagnostic.Deformation.Addition.h₁,
  SHIGURE.Diagnostic.Deformation.Addition.h₀_single,
  SHIGURE.Diagnostic.Deformation.Addition.h₁_single,
  SHIGURE.Diagnostic.Deformation.Addition.strong,
  SHIGURE.Diagnostic.Deformation.Addition.strong_supported,
  SHIGURE.Diagnostic.Deformation.Addition.sparse,
  SHIGURE.Diagnostic.Deformation.Addition.sparse_mono,
  SHIGURE.Diagnostic.Deformation.Addition.loop_distinct,
  SHIGURE.Diagnostic.Deformation.Addition.sparse_pair,
  SHIGURE.Diagnostic.Deformation.Chain,
  SHIGURE.Diagnostic.Deformation.Strong,
  SHIGURE.Diagnostic.Deformation.Chain.ident,
  SHIGURE.Diagnostic.Deformation.Strong.ident,
  SHIGURE.Diagnostic.Deformation.on_basis,
  SHIGURE.Diagnostic.Deformation.liftChain,
  SHIGURE.Diagnostic.Deformation.liftChain_apply,
  SHIGURE.Diagnostic.Deformation.Chain.comp,
  SHIGURE.Diagnostic.Deformation.Strong.trans,
  SHIGURE.Diagnostic.Deformation.Keeps.comp,
  SHIGURE.Diagnostic.Deformation.Keeps.add,
  SHIGURE.Diagnostic.Deformation.Chain.Supported.comp,
  SHIGURE.Diagnostic.Deformation.Strong.Supported.trans,
  SHIGURE.Diagnostic.Deformation.embed_boundary1,
  SHIGURE.Diagnostic.Deformation.embed_boundary2,
  SHIGURE.Diagnostic.Deformation.Chain.restrict,
  SHIGURE.Diagnostic.Deformation.Chain.embed_restrict_v,
  SHIGURE.Diagnostic.Deformation.Chain.embed_restrict_e,
  SHIGURE.Diagnostic.Deformation.Chain.embed_restrict_f,
  SHIGURE.Diagnostic.Deformation.Chain.pull_comm₁,
  SHIGURE.Diagnostic.Deformation.Chain.pull_comm₂,
  SHIGURE.Diagnostic.Deformation.Chain.pull,
  SHIGURE.Diagnostic.Deformation.Chain.pull_zero,
  SHIGURE.Diagnostic.Deformation.Chain.pull_one,
  SHIGURE.Diagnostic.Deformation.Chain.pull_two,
  SHIGURE.Diagnostic.Deformation.Strong.pull_rs,
  SHIGURE.Diagnostic.Deformation.Strong.pull_hom₀,
  SHIGURE.Diagnostic.Deformation.Strong.pull_hom₁,
  SHIGURE.Diagnostic.Deformation.Strong.pull_hom₂,
  SHIGURE.Diagnostic.Deformation.Strong.pullHomotopy,
  SHIGURE.Diagnostic.Deformation.Strong.pullHomotopy_one,
  SHIGURE.Diagnostic.Deformation.Strong.pullHomotopy_two,
  SHIGURE.Diagnostic.Deformation.Strong.pullEquiv,
  SHIGURE.Diagnostic.Deformation.Strong.cohomologyIso,
  SHIGURE.Diagnostic.Deformation.inclusion,
  SHIGURE.Diagnostic.Deformation.embed_inclusion,
  SHIGURE.Diagnostic.Deformation.inclusion_injective,
  SHIGURE.Diagnostic.Deformation.inclusion_refl,
  SHIGURE.Diagnostic.Deformation.inclusion_trans,
  SHIGURE.Diagnostic.Deformation.Keeps.inclusion_cut,
  SHIGURE.Diagnostic.Deformation.Chain.inclusion,
  SHIGURE.Diagnostic.Deformation.Chain.inclusion_restrict_v,
  SHIGURE.Diagnostic.Deformation.Chain.inclusion_restrict_e,
  SHIGURE.Diagnostic.Deformation.Chain.inclusion_restrict_f,
  SHIGURE.Diagnostic.Deformation.Strong.inclusion_restrict_h₀,
  SHIGURE.Diagnostic.Deformation.Strong.inclusion_restrict_h₁,
  SHIGURE.Diagnostic.Deformation.Rename,
  SHIGURE.Diagnostic.Deformation.Rename.refl,
  SHIGURE.Diagnostic.Deformation.Rename.symm,
  SHIGURE.Diagnostic.Deformation.side,
  SHIGURE.Diagnostic.Deformation.Rename.side_eq,
  SHIGURE.Diagnostic.Deformation.Strong.restrict,
  SHIGURE.Diagnostic.Deformation.Strong.visibleIso,
  SHIGURE.Diagnostic.Deformation.Keeps,
  SHIGURE.Diagnostic.Deformation.Chain.Supported,
  SHIGURE.Diagnostic.Deformation.Strong.Supported,
  SHIGURE.Diagnostic.Deformation.Seen,
  SHIGURE.Diagnostic.Deformation.embed,
  SHIGURE.Diagnostic.Deformation.embed_single,
  SHIGURE.Diagnostic.Deformation.embed_injective,
  SHIGURE.Diagnostic.Deformation.cut,
  SHIGURE.Diagnostic.Deformation.Keeps.embed_cut,
  SHIGURE.Diagnostic.Deformation.keeps_of_single,
  SHIGURE.Diagnostic.Deformation.sparse_keeps,
  SHIGURE.Diagnostic.Deformation.sparse_fails,
  SHIGURE.Diagnostic.Deformation.loop_return,
  SHIGURE.Diagnostic.Deformation.loop_failure,
  SHIGURE.Diagnostic.Deformation.Rename.chain,
  SHIGURE.Diagnostic.Deformation.Rename.chain_v,
  SHIGURE.Diagnostic.Deformation.Rename.chain_e,
  SHIGURE.Diagnostic.Deformation.Rename.chain_f,
  SHIGURE.Diagnostic.Deformation.Rename.symm_chain_v,
  SHIGURE.Diagnostic.Deformation.Rename.symm_chain_e,
  SHIGURE.Diagnostic.Deformation.Rename.symm_chain_f,
  SHIGURE.Diagnostic.Deformation.Rename.strong,
  SHIGURE.Diagnostic.Deformation.Rename.chain_supported,
  SHIGURE.Diagnostic.Deformation.Rename.strong_supported,
  SHIGURE.Diagnostic.Deformation.sparse_same,
  SHIGURE.Diagnostic.Deformation.sparse_ne_full,
  SHIGURE.Diagnostic.Deformation.Chain.comp_v_apply,
  SHIGURE.Diagnostic.Deformation.Chain.comp_e_apply,
  SHIGURE.Diagnostic.Deformation.Chain.comp_f_apply,
  SHIGURE.Diagnostic.Deformation.Strong.trans_r,
  SHIGURE.Diagnostic.Deformation.Strong.trans_s,
  SHIGURE.Diagnostic.Deformation.Strong.trans_h₀_apply,
  SHIGURE.Diagnostic.Deformation.Strong.trans_h₁_apply,
  SHIGURE.Diagnostic.Deformation.Strong.pullEquiv_hom,
  SHIGURE.Diagnostic.Deformation.Strong.pullEquiv_inv,
  SHIGURE.Diagnostic.Deformation.Strong.cohomologyIso_hom,
  SHIGURE.Diagnostic.Deformation.Strong.cohomologyIso_inv,
  SHIGURE.Diagnostic.Deformation.Chain.inclusion_v,
  SHIGURE.Diagnostic.Deformation.Chain.inclusion_e,
  SHIGURE.Diagnostic.Deformation.Chain.inclusion_f,
  SHIGURE.Diagnostic.Deformation.Rename.strong_r,
  SHIGURE.Diagnostic.Deformation.Rename.strong_s,
  SHIGURE.Diagnostic.Deformation.Rename.strong_h₀,
  SHIGURE.Diagnostic.Deformation.Rename.strong_h₁
]

end SHIGURE.AxiomAudit.Part5Addition

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Addition
