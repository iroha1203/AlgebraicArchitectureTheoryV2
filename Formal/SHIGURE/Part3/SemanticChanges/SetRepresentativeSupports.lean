import Formal.SHIGURE.Part1.ContextSelectedCategories
import Formal.SHIGURE.Part1.IdentityInterpretation
import Formal.SHIGURE.Part1.ContextExamples

/-! # Supports of the original set interpretation and its actual proof trees

## Implementation notes

The support predicate reads the selected representative itself, including
all five kinds of its original derivation trees. It asks for retained names
and tree leaves, and has no restricted interpretation or semantic square as
a field. The latter will be constructed from these original syntactic data.
-/

universe u
namespace SHIGURE.SemanticChanges.SetTheory
open SHIGURE.DeclarationContext

/-- The selected representative and every original inference tree fit in the two contexts. -/
structure RepresentativeSupported {P Q : PrimitivePresentation.{u}}
    (I : Interpretation P.theory Q.theory) (U : DeclarationContext P)
    (V : DeclarationContext Q) : Prop where
  /-- The sort map retains every originally selected sort. -/
  sorts : ∀ s, Declaration.sort s ∈ U.declarations →
    Declaration.sort (I.onSort s) ∈ V.declarations
  /-- Retain the actual value graph of every selected operation translation. -/
  operations : ∀ op, Declaration.ofOperation op ∈ U.declarations →
    Declaration.formulaSupport (I.translation.operation op).graph ⊆ V.declarations
  /-- Retain the original translated relation formula. -/
  relations : ∀ r, Declaration.relation r ∈ U.declarations →
    Declaration.formulaSupport (I.translation.relation r) ⊆ V.declarations
  /-- Retain the original partial-domain formula. -/
  domains : ∀ p, Declaration.partialOp p ∈ U.declarations →
    Declaration.formulaSupport (I.translation.partialDomain p) ⊆ V.declarations
  /-- Read the totality proof actually stored in the representative. -/
  total : ∀ f, Declaration.total f ∈ U.declarations →
    Declaration.derivation (I.total f) ⊆ V.declarations
  /-- Read the marked-operation totality proof actually stored in the representative. -/
  quantity : ∀ q, Declaration.quantity q ∈ U.declarations →
    Declaration.derivation (I.quantity q) ⊆ V.declarations
  /-- Read the designated-domain-to-defined proof of each retained partial operation. -/
  partialDefined : ∀ p, Declaration.partialOp p ∈ U.declarations →
    Declaration.derivation (I.partialDefined p) ⊆ V.declarations
  /-- Read the converse domain proof of each retained partial operation. -/
  definedPartial : ∀ p, Declaration.partialOp p ∈ U.declarations →
    Declaration.derivation (I.definedPartial p) ⊆ V.declarations
  /-- Read each retained required Law's original translated inference tree. -/
  preserves : ∀ l : P.theory.LawName, Declaration.law l.val ∈ U.declarations →
    Declaration.derivation (I.preserves l) ⊆ V.declarations

/-- Every original representative, including its original proof trees, fits the full target context. -/
theorem representativeSupported_full {P Q : PrimitivePresentation.{u}}
    (I : Interpretation P.theory Q.theory) (U : DeclarationContext P) :
    RepresentativeSupported I U (full Q) := by
  constructor
  · intro s hs; exact Set.mem_univ _
  all_goals intros; exact Set.subset_univ _

/-- The actual required-inverse-Law presentation has a supported identity representative. -/
theorem inverseLaw_identity_supported :
    RepresentativeSupported (Interpretation.identity Chapter3.OmittedLaw.presentation.theory)
      Chapter3.OmittedLaw.whole Chapter3.OmittedLaw.whole :=
  representativeSupported_full _ _

/-- Removing even the shared sort rejects the original representative. -/
theorem inverseLaw_identity_not_supported_empty :
    ¬ RepresentativeSupported (Interpretation.identity Chapter3.OmittedLaw.presentation.theory)
      Chapter3.OmittedLaw.whole (empty Chapter3.OmittedLaw.presentation) := by
  intro h
  exact Set.notMem_empty _ (h.sorts () (Set.mem_univ _))

/-- The same presentation has an actual set-valued model of its required Law. -/
noncomputable def inverseLaw_selectedModel :
    Model (DeclarationContext.Selected.theory Chapter3.OmittedLaw.whole) :=
  (DeclarationContext.Selected.readFunctor _).obj Chapter3.OmittedLaw.fullModel

end SHIGURE.SemanticChanges.SetTheory
