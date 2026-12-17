import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicCriterion
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicExt
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicLine
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicProjection
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPublicRelation

/-! # Kernel audit for the public relations of Theorem 11.12 -/

namespace SHIGURE.AxiomAudit.Part4SubdivisionPublic

/-- The Section 11.8 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Subdivision.Factor.relation_iff,
  SHIGURE.Ariadne.Subdivision.Factor.retarget,
  SHIGURE.Ariadne.Subdivision.Factor.target_iff,
  SHIGURE.Ariadne.Subdivision.Factor.readOld,
  SHIGURE.Ariadne.Subdivision.Factor.readNew,
  SHIGURE.Ariadne.Subdivision.Factor.readOld_keep,
  SHIGURE.Ariadne.Subdivision.Factor.readNew_keep,
  SHIGURE.Ariadne.Subdivision.Factor.visible_first,
  SHIGURE.Ariadne.Subdivision.Factor.visible_loop,
  SHIGURE.Ariadne.Subdivision.Factor.unsplit_public,
  SHIGURE.Ariadne.Subdivision.Factor.public_old_ext,
  SHIGURE.Ariadne.Subdivision.Factor.public_new_ext,
  SHIGURE.Ariadne.Subdivision.Factor.publicLine,
  SHIGURE.Ariadne.Subdivision.Factor.public_fold,
  SHIGURE.Ariadne.Subdivision.Factor.public_projection,
  SHIGURE.Ariadne.Subdivision.Factor.public_restore,
  SHIGURE.Ariadne.Subdivision.Factor.public_iff,
  SHIGURE.Ariadne.Subdivision.Factor.public_relation,
  SHIGURE.Ariadne.Subdivision.Factor.target_relation
]

end SHIGURE.AxiomAudit.Part4SubdivisionPublic

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SubdivisionPublic
