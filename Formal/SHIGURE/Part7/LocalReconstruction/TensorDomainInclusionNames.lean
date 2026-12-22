import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusion
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainBaseSquare

/-! # Restricting inclusion Laws along declaration names in Theorem 22.2a(1)

## Implementation notes

Rename the common input list of Setting 10.1 once, keeping each position
even when the sort map identifies two sorts. Renaming the two submodules
in separate ambient tensors would leave their order comparison ill-typed.
The input equivalence for this list transports both submodules, so its
surjectivity reflects inclusion without any assumption on satisfaction.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Inclusions

open TensorRealization TensorDomainStructure Extension SemanticChanges.TensorTheory
open DomainLaws (At Clause)

variable {R : Type u} [CommRing R] {σ τ : Signature.{u}} (n : SignatureNames σ τ)
    {ss : List σ.SortType}

/-- The typing equations of a declaration selection put each relation or
partial domain in the tensor indexed by the renamed input list. -/
def renameAt (d : At σ ss) : At τ (ss.map n.onSort) :=
  ⟨Sum.map n.onRel n.onPartial d.val, by
    obtain ⟨d, rfl⟩ := d
    cases d with
    | inl r => exact (n.relInputs r).symm
    | inr p => exact (congrArg Arity.inputs (n.partialArity p)).symm⟩

/-- Rename the two declarations of a Setting 10.1 inclusion Law, preserving
their order and their shared ordered list of arguments. -/
def rename (c : Clause σ) : Clause τ :=
  ⟨c.1.map n.onSort, renameAt n c.2.1, renameAt n c.2.2⟩

/-- Restating the input list in `declared` has the same effect as using the
typing equality of the slot directly in the input equivalence. -/
private theorem declared_comap (A : Diagrams R τ) {ts : List τ.SortType}
    (h : ss.map n.onSort = ts) (d : At τ ts) :
    (slot A d.val).comap (domainInputs A.toTensorStructure n.onSort ss _
      (h.trans d.property.symm)).toLinearMap =
    (declared A d).comap (domainInputs A.toTensorStructure n.onSort ss _ h).toLinearMap := by
  obtain ⟨d, rfl⟩ := d
  rfl

/-- Each declaration in the restricted diagram is the inverse image of its
renamed submodule under the input equivalence common to the entire Law. -/
theorem declared_pullback (A : Diagrams R τ) (d : At σ ss) :
    declared ((domainPullback (Declarations.names R n)).obj A) d =
      (declared A (renameAt n d)).comap
        (domainInputs A.toTensorStructure n.onSort ss _ rfl).toLinearMap := by
  rw [← declared_comap n A rfl (renameAt n d)]
  obtain ⟨d, rfl⟩ := d
  cases d <;> rfl

/-- For Theorem 22.2a(1), a typed selection of names alone preserves and
reflects satisfaction of each renamed inclusion Law on every diagram. -/
theorem holds_rename_iff (A : Diagrams R τ) (c : Clause σ) :
    Holds A (rename n c) ↔ Holds ((domainPullback (Declarations.names R n)).obj A) c := by
  rw [holds_iff, holds_iff, declared_pullback, declared_pullback]
  let e := domainInputs A.toTensorStructure n.onSort c.1 _ rfl
  exact (Submodule.comap_le_comap_iff_of_surjective (f := e.toLinearMap) e.surjective).symm

end SHIGURE.Reconstruction.TensorDomains.Inclusions
