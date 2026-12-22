import Formal.SHIGURE.Part2.Tensor.DomainStructures
import Formal.SHIGURE.Part7.LocalReconstruction.PartialTables
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphObjects

/-! # Tensor tables with relation and partial-operation declarations

## Implementation notes

A relation is tested in the whole input tensor. For a partial operation
the declared domain, its inclusion and the graph of values are tested
in the same coordinates. Restricting membership tests to pure tensors
would lose information about the value on a sum of tensors. Keeping
both families over a fixed ordinary table until the final reindexing
avoids selecting transport maps separately for the value and its domain.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.TensorDomains

open TensorRealization

/-- Independent tables for the submodule version of Theorem 22.2a(1). -/
structure Object (R : Type u) [CommRing R] (σ : Signature.{u}) where
  /-- The module declarations, total operations and quantities. -/
  ordinary : TensorGraphs.Object R σ
  /-- Membership and inclusion tests for every named relation. -/
  rel (r : σ.Rel) : DomainTables R (InputTensor R ordinary.assemble.carrier (σ.relInputs r))
  /-- A domain, its inclusion and all the partial values, without any extension
  of the value map to undefined arguments. -/
  op (p : σ.Partial) :
    PartialTables R (InputTensor R ordinary.assemble.carrier (σ.partialArity p).inputs)
      (ordinary.assemble.carrier (σ.partialArity p).output)

namespace Object

variable {R : Type u} [CommRing R] {σ : Signature.{u}}

/-- Assemble the typed submodules on the reconstructed modules and the linear
map on each submodule. No hypothesis on scalar change is used here. -/
def assemble (A : Object R σ) : TensorDomainStructure.Diagrams R σ where
  toTensorStructure := A.ordinary.assemble
  rel r := (A.rel r).native
  dom p := (A.op p).domain.native
  partialValue p := (A.op p).value

/-- Reading a relation in Theorem 22.2a(1) tests the entire input tensor. -/
theorem relation_iff (A : Object R σ) (r : σ.Rel) (x) :
    (A.rel r).member.value x ↔ x ∈ A.assemble.rel r :=
  (A.rel r).member_iff x

/-- The prescribed inclusion is determined by the original relation entries. -/
theorem relation_inclusion_iff (A : Object R σ) (r : σ.Rel) (x y) :
    (A.rel r).inclusion.value (x, y) ↔
      ∃ t : A.assemble.rel r, t.val = x ∧ (A.assemble.rel r).subtype t = y :=
  (A.rel r).inclusion_iff x y

/-- The domain can be tested independently of a proposed output. -/
theorem domain_iff (A : Object R σ) (p : σ.Partial) (x) :
    (A.op p).domain.member.value x ↔ x ∈ A.assemble.dom p :=
  (A.op p).domain.member_iff x

/-- The inclusion of a partial domain retains every point of the submodule. -/
theorem domain_inclusion_iff (A : Object R σ) (p : σ.Partial) (x y) :
    (A.op p).domain.inclusion.value (x, y) ↔
      ∃ t : A.assemble.dom p, t.val = x ∧ (A.assemble.dom p).subtype t = y :=
  (A.op p).domain.inclusion_iff x y

/-- A partial output is reported exactly when the input is defined and the
specified linear value is the proposed one. -/
theorem partial_iff (A : Object R σ) (p : σ.Partial) (x y) :
    (A.op p).graph.value (x, y) ↔
      ∃ h : x ∈ A.assemble.dom p, A.assemble.partialValue p ⟨x, h⟩ = y :=
  (A.op p).graph_iff x y

/-- Local entries in Theorem 22.2a(1) over fixed ordinary tensor tables. -/
private abbrev Entries (C : TensorGraphs.Object R σ) :=
  ((r : σ.Rel) → DomainTables R (InputTensor R C.assemble.carrier (σ.relInputs r))) ×
  ((p : σ.Partial) → PartialTables R (InputTensor R C.assemble.carrier (σ.partialArity p).inputs)
    (C.assemble.carrier (σ.partialArity p).output))

/-- Native entries over an ordinary tensor structure. The partial value is
typed over the actual domain that precedes it in the dependent sum. -/
private abbrev Data (A : TensorStructure R σ) :=
  ((r : σ.Rel) → Submodule R (InputTensor R A.carrier (σ.relInputs r))) ×
  ((p : σ.Partial) → Σ D : Submodule R (InputTensor R A.carrier (σ.partialArity p).inputs),
    D →ₗ[R] A.carrier (σ.partialArity p).output)

/-- Expose the ordinary tables as the common index for all declarations. -/
private def unpack : Object R σ ≃ Σ C : TensorGraphs.Object R σ, Entries C where
  toFun A := ⟨A.ordinary, A.rel, A.op⟩
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Recover both families while the index is held fixed. -/
private def families (C : TensorGraphs.Object R σ) : Entries C ≃ Data C.assemble :=
  Equiv.prodCongr
    (Equiv.piCongrRight fun _ => (DomainTables.equiv R _).symm)
    (Equiv.piCongrRight fun _ => (PartialTables.equiv R _ _).symm)

/-- Combine the recovered data in the order used by the Part 2 diagrams. -/
private def pack : (Σ A : TensorStructure R σ, Data A) ≃ TensorDomainStructure.Diagrams R σ where
  toFun t := ⟨t.1, t.2.1, fun p => (t.2.2 p).1, fun p => (t.2.2 p).2⟩
  invFun A := ⟨A.toTensorStructure, A.rel, fun p => ⟨A.dom p, A.partialValue p⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Theorem 22.2a(1) on objects with no Law or scalar-extension restriction.
Changing the ordinary tensor index after recovering the entries transports
their input and output types simultaneously. -/
def equiv (R : Type u) [CommRing R] (σ : Signature.{u}) :
    Object R σ ≃ TensorDomainStructure.Diagrams R σ :=
  unpack.trans ((Equiv.sigmaCongrRight families).trans
    ((Equiv.sigmaCongrLeft (β := Data) (TensorGraphs.Object.equiv R σ)).trans pack))

/-- The forward map uses exactly the independent component assemblies. -/
theorem equiv_apply (A : Object R σ) : equiv R σ A = A.assemble := rfl

/-- Record the graphs, memberships and inclusions of a Part 2 diagram. -/
def read (A : TensorDomainStructure.Diagrams R σ) : Object R σ := (equiv R σ).symm A

/-- Reading leaves the ordinary operation and quantity tables unchanged. -/
theorem read_ordinary (A : TensorDomainStructure.Diagrams R σ) :
    (read A).ordinary = TensorGraphs.Object.read A.toTensorStructure := rfl

/-- Simplification cancels reading followed by assembly on Part 2 diagrams. -/
@[simp] theorem assemble_read (A : TensorDomainStructure.Diagrams R σ) :
    (read A).assemble = A :=
  (equiv R σ).apply_symm_apply A

/-- Simplification removes assembly followed by reading on all local entries. -/
@[simp] theorem read_assemble (A : Object R σ) : read A.assemble = A := by
  apply (equiv R σ).injective
  rw [equiv_apply, equiv_apply, assemble_read]

/-- Reading recovers the actual relation, with its type transported along
the equality of reconstructed ordinary tensor structures. -/
theorem read_rel (A : TensorDomainStructure.Diagrams R σ) (r : σ.Rel) :
    HEq ((read A).rel r) (DomainTables.read (A.rel r)) := by
  obtain ⟨B, rfl⟩ := (equiv R σ).surjective A
  rw [equiv_apply, read_assemble]
  exact heq_of_eq (DomainTables.read_native (B.rel r)).symm

/-- Reading simultaneously recovers the actual domain and its value map. -/
theorem read_op (A : TensorDomainStructure.Diagrams R σ) (p : σ.Partial) :
    HEq ((read A).op p) (PartialTables.read (A.dom p) (A.partialValue p)) := by
  obtain ⟨B, rfl⟩ := (equiv R σ).surjective A
  rw [equiv_apply, read_assemble]
  exact heq_of_eq (PartialTables.read_value (B.op p)).symm

/-- The assembled diagram determines every entry of the compatible tables. -/
theorem ext {A B : Object R σ} (h : A.assemble = B.assemble) : A = B :=
  (equiv R σ).injective h

end Object

end SHIGURE.Reconstruction.TensorDomains
