import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnActData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnActLaws
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnActTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnAtomData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnAtomPresentation
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnAtomRelations
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordNormal
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordRestriction
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordTest
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordUnique

/-! # Kernel audit for the operation words for the primitive cyclic family -/

namespace SHIGURE.AxiomAudit.Part4TurnWord

/-- The Section 12.4 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Rotation.Graph.moveBy,
  SHIGURE.Rotation.Graph.act,
  SHIGURE.Rotation.Graph.act_apply,
  SHIGURE.Rotation.Graph.act_of,
  SHIGURE.Rotation.Graph.wordAction,
  SHIGURE.Rotation.Graph.cut_act,
  SHIGURE.Rotation.Graph.act_trivial,
  SHIGURE.Rotation.Graph.act_fixed,
  SHIGURE.Rotation.Graph.transitive,
  SHIGURE.Rotation.Graph.Test.sampleState,
  SHIGURE.Rotation.Graph.Test.fixes_sample,
  SHIGURE.Rotation.Graph.Test.moves_sample,
  SHIGURE.Rotation.Graph.atoms,
  SHIGURE.Rotation.Graph.atom_ext,
  SHIGURE.Rotation.Graph.repeatOp,
  SHIGURE.Rotation.Graph.empty_atom,
  SHIGURE.Rotation.Graph.cutAtom,
  SHIGURE.Rotation.Graph.supported,
  SHIGURE.Rotation.Graph.relations_cut,
  SHIGURE.Rotation.Graph.presentation,
  SHIGURE.Rotation.Graph.generators,
  SHIGURE.Rotation.Graph.relations,
  SHIGURE.Rotation.Graph.of_identity,
  SHIGURE.Rotation.Graph.of_product,
  SHIGURE.Rotation.Graph.perform,
  SHIGURE.Rotation.Graph.perform_of,
  SHIGURE.Rotation.Graph.perform_relations,
  SHIGURE.Rotation.Graph.of_relation,
  SHIGURE.Rotation.Graph.letter,
  SHIGURE.Rotation.Graph.letter_one,
  SHIGURE.Rotation.Graph.letter_mul,
  SHIGURE.Rotation.Graph.letter_inv,
  SHIGURE.Rotation.Graph.normal,
  SHIGURE.Rotation.Graph.perform_cut,
  SHIGURE.Rotation.Graph.perform_cut_apply,
  SHIGURE.Rotation.Graph.Test.one_relation,
  SHIGURE.Rotation.Graph.Test.nonzero_relation,
  SHIGURE.Rotation.Graph.relation_iff,
  SHIGURE.Rotation.Graph.letter_injective,
  SHIGURE.Rotation.Graph.unique_letter,
  SHIGURE.Rotation.Graph.empty_semantic
]

end SHIGURE.AxiomAudit.Part4TurnWord

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TurnWord
