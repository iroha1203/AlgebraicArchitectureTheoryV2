import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclArrow
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclChange
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclExample
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclMove
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclPredicates
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclRules
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclSquares
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclTuple
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclValue

/-! # Kernel audit for declaration descent of sheaf primitives in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4SheafDecl

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DeclFields.slots,
  SHIGURE.DeclFields.slotsMap,
  SHIGURE.DeclFields.slotsIso,
  SHIGURE.DeclFields.arrowField,
  SHIGURE.DeclFields.Change,
  SHIGURE.DeclFields.changes,
  SHIGURE.DeclFields.emptyField,
  SHIGURE.DeclFields.emptyChange,
  SHIGURE.DeclFields.arrowChange,
  SHIGURE.SheafDecl.Example.profile,
  SHIGURE.SheafDecl.Example.labels,
  SHIGURE.SheafDecl.Example.bundle,
  SHIGURE.SheafDecl.Example.marked,
  SHIGURE.SheafDecl.Example.contrast,
  SHIGURE.SheafDecl.le_preimage_inv_hom,
  SHIGURE.SheafDecl.movePartial,
  SHIGURE.SheafDecl.movePartial_forward,
  SHIGURE.SheafDecl.movePartial_backward,
  SHIGURE.SheafDecl.partialChange,
  SHIGURE.SheafDecl.relation,
  SHIGURE.SheafDecl.PartialValue,
  SHIGURE.SheafDecl.partialOp,
  SHIGURE.SheafDecl.relationChange,
  SHIGURE.SheafDecl.rules,
  SHIGURE.SheafDecl.transport,
  SHIGURE.SheafDecl.isEquivalence,
  SHIGURE.SheafDecl.Example.relation_contrast,
  SHIGURE.SheafDecl.Example.extension,
  SHIGURE.SheafDecl.Example.total_contrast,
  SHIGURE.SheafDecl.tuples,
  SHIGURE.SheafDecl.output,
  SHIGURE.SheafDecl.total,
  SHIGURE.SheafDecl.totalChange,
  SHIGURE.SheafDecl.Example.other,
  SHIGURE.SheafDecl.Example.primitive_contrast
]

end SHIGURE.AxiomAudit.Part4SheafDecl

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SheafDecl
