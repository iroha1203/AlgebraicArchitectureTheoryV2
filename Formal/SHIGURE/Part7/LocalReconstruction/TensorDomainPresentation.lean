import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainUnit
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphExtension

/-! # The free presentation of a change of tensor submodule diagrams

## Implementation notes

Theorem 22.2a(1) presents each changed carrier by formal sums modulo
the additive, zero and scalar relations. Present the input tensor in the
same coordinates at each occurrence of a sort. Membership and the partial
graph are images in those coordinates, using a single domain tensor for
both entries of each graph. Extending only the tuples of individual
generators would not test sums of domain tensors.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure
open scoped TensorProduct

section Coordinates

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {M N X Y Z : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]

/-- Rewriting the input coordinates changes neither the positive nor the
negative tests in the image of a relation. -/
private theorem coordinate_member (D : DomainTables R M)
    (e : S ⊗[R] M ≃ₗ[S] X) (q : Y ≃ₗ[S] X) (y : Y) :
    (D.change S (e.trans q.symm)).member.value y ↔ (D.change S e).member.value (q y) := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, q.symm_apply_eq.mp hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, q.symm_apply_eq.mpr hz⟩

/-- Coordinates on the input and output can be changed simultaneously,
because the two entries have a common preimage in the tensor of the domain. -/
private theorem coordinate_graph (F : PartialTables R M N) (h : F.domain.Admits S)
    (e : S ⊗[R] M ≃ₗ[S] X) (q : Y ≃ₗ[S] X) (d : Z ≃ₗ[S] S ⊗[R] N) (y : Y) (z : Z) :
    (F.change S (e.trans q.symm) d.symm h).graph.value (y, z) ↔
      (F.change S e (LinearEquiv.refl S _) h).graph.value (q y, d z) := by
  constructor
  · rintro ⟨w, hy, hz⟩
    exact ⟨w, q.symm_apply_eq.mp hy, d.symm_apply_eq.mp hz⟩
  · rintro ⟨w, hy, hz⟩
    exact ⟨w, q.symm_apply_eq.mpr hy, d.symm_apply_eq.mpr hz⟩

end Coordinates

variable {R : Type u} [CommRing R] {σ : Signature.{u}} (S : Type u) [CommRing S] [Algebra R S]

/-- The comparison on the tensor of the presented generators, at every
typed position of an operation or relation. -/
def compareInputs (A : Diagrams R σ) (Γ : List σ.SortType) :
    InputTensor S (PresentedExtension.carriers S A.carrier) Γ ≃ₗ[S]
      InputTensor S (extendCarriers R A.carrier S) Γ :=
  PiTensorProduct.congr fun i : TensorPosition Γ =>
    PresentedExtension.tensorEquiv R S (A.carrier i.1)

/-- Identify the original scalar-extended tensor with the input module of
the generator presentation. -/
def presentedInput (A : Diagrams R σ) (Γ : List σ.SortType) :
    S ⊗[R] InputTensor R A.carrier Γ ≃ₗ[S]
      InputTensor S (PresentedExtension.carriers S A.carrier) Γ :=
  (inputTensorBaseChange R A.carrier S Γ).trans (compareInputs S A Γ).symm

/-- The input and output of a graph entry come from one tensor in the extended domain.
For a sum of pure tensors, the value is the corresponding S-linear combination
of the generator classes of the original outputs. -/
def presentedOp (A : Diagrams R σ) (a : Allows S A) (p : σ.Partial) :=
  (opTable A p).change S (presentedInput S A (σ.partialArity p).inputs)
    (PresentedExtension.tensorEquiv R S (A.carrier (σ.partialArity p).output)).symm (a p)

/-- The presented diagram uses the prescribed free quotient on every carrier
and the actual image submodules of its input tensors. -/
def presented (A : Diagrams R σ) (a : Allows S A) : Diagrams S σ where
  toTensorStructure := PresentedExtension.structureOver S A.toTensorStructure
  rel r := ((relTable A r).change S (presentedInput S A (σ.relInputs r))).native
  dom p := (presentedOp S A a p).domain.native
  partialValue p := (presentedOp S A a p).value

/-- Re-reading a partial operation on the quotient recovers all its graph entries. -/
theorem presented_graph (A : Diagrams R σ) (a : Allows S A) (p : σ.Partial) :
    opTable (presented S A a) p = presentedOp S A a p :=
  PartialTables.read_value (presentedOp S A a p)

/-- The comparison of Theorem 22.2a(1) with the tensor construction on all
relation and partial-operation declarations, including negative tests. -/
def quotientIso (A : Diagrams R σ) (a : Allows S A) : presented S A a ≅ change S A a := by
  refine isoOfTests (PresentedExtension.structureIso S A.toTensorStructure) ?_ ?_
  · intro r x
    exact coordinate_member S (relTable A r) (inputTensorBaseChange R A.carrier S _)
      (compareInputs S A (σ.relInputs r)) x
  · intro p x y
    rw [presented_graph, opTable_change]
    exact coordinate_graph S (opTable A p) (a p) (inputTensorBaseChange R A.carrier S _)
      (compareInputs S A (σ.partialArity p).inputs)
      (PresentedExtension.tensorEquiv R S (A.carrier (σ.partialArity p).output)) x y

/-- The comparison sends the class of each original generator to its unit tensor. -/
theorem quotient_generator (A : Diagrams R σ) (a : Allows S A) (s : σ.SortType) (x : A.carrier s) :
    ((quotientIso S A a).hom.val s).hom (PresentedExtension.point R S (A.carrier s) x) =
      (1 : S) ⊗ₜ[R] x :=
  PresentedExtension.tensorEquiv_point S x

end SHIGURE.Reconstruction.TensorDomains.Extension
