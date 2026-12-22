import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainObjects
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleComparison
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphMaps

/-! # Comparing tensor tables with specified domains

Membership and partial graph entries are preserved in the forward
direction. In particular an input may become defined after applying
a comparison. All carrier graphs come from the ordinary tensor tables.

## Implementation notes

Theorem 22.2a(1) uses the input tensor map induced by the ordinary carrier graphs.
Forward preservation of the partial graph supplies the restricted map on its domain.
Choosing an inverse there would force reflection of definedness and exclude valid
noninvertible comparisons.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Object

open CategoryTheory TensorRealization

variable {R : Type u} [CommRing R] {σ : Signature.{u}}

/-- Extend the maps computed from the carrier graphs to a full input tensor. -/
def onInput {A B : TensorGraphs.Object R σ} (f : A ⟶ B) (Γ : List σ.SortType) :
    InputTensor R A.assemble.carrier Γ →ₗ[R] InputTensor R B.assemble.carrier Γ :=
  TensorDomainStructure.inputMap (TensorGraphs.Object.assembleMap f) Γ

/-- The local comparison of Theorem 22.2a(1), including the two extra tests
for every relation and partial operation. -/
structure Hom (A B : Object R σ) where
  /-- Maps of ordinary carrier tables with their operation preservation tests. -/
  underlying : A.ordinary ⟶ B.ordinary
  /-- Membership of every tensor in each declared relation is preserved. -/
  relation (r : σ.Rel) : (A.rel r).Sends (B.rel r) (onInput underlying (σ.relInputs r))
  /-- The partial graph condition tests domain and output together. -/
  partialGraph (p : σ.Partial) : (A.op p).Preserves (B.op p)
    (onInput underlying (σ.partialArity p).inputs)
    ((TensorGraphs.Object.assembleMap underlying).onSort (σ.partialArity p).output)

variable {A B : Object R σ}

/-- The underlying ordinary graphs determine the relation and partial comparison
in Theorem 22.2a(1), since the preservation tests are propositions. -/
@[ext] theorem Hom.ext {f g : Hom A B} (e : f.underlying = g.underlying) : f = g := by
  cases f
  cases g
  cases e
  rfl

/-- Read the two preservation tests as a linear family in Part 2. -/
def Hom.toLinear (f : Hom A B) : TensorDomainStructure.LinearArrow A.assemble B.assemble where
  underlying := TensorGraphs.Object.assembleMap f.underlying
  relation r x := f.relation r x.val x.property
  domain p x := (f.partialGraph p).sends x.val x.property
  value p x := (f.partialGraph p).value x

/-- Read the carrier graphs of an arbitrary Part 2 linear family. The inverse to
ordinary assembly is applied once and used on both sorts of input tensors. -/
def ofLinear (f : TensorDomainStructure.LinearArrow A.assemble B.assemble) : Hom A B := by
  let e := TensorGraphs.Object.homEquiv A.ordinary B.ordinary
  let g := e.symm f.underlying
  have u : TensorGraphs.Object.assembleMap g = f.underlying := e.apply_symm_apply _
  refine ⟨g, ?_, ?_⟩
  · intro r
    rw [onInput, u]
    exact fun x hx => f.relation r ⟨x, hx⟩
  · intro p
    rw [onInput, u]
    intro x y h
    obtain ⟨hx, rfl⟩ := ((A.op p).graph_iff x y).mp h
    exact ((B.op p).graph_iff _ _).mpr ⟨f.domain p ⟨x, hx⟩, (f.value p ⟨x, hx⟩).symm⟩

/-- Forgetting the two tests commutes with recording the ordinary maps. -/
theorem ofLinear_underlying (f : TensorDomainStructure.LinearArrow A.assemble B.assemble) :
    (ofLinear f).underlying =
      (TensorGraphs.Object.homEquiv A.ordinary B.ordinary).symm f.underlying := rfl

/-- Carrier maps determine a linear family, including its unique domain factors. -/
private theorem linear_ext {f g : TensorDomainStructure.LinearArrow A.assemble B.assemble}
    (h : f.underlying = g.underlying) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Exact correspondence of Theorem 22.2a(1) with all preserving linear maps,
without an invertibility or reflection hypothesis. -/
def linearEquiv (A B : Object R σ) :
    Hom A B ≃ TensorDomainStructure.LinearArrow A.assemble B.assemble where
  toFun := Hom.toLinear
  invFun := ofLinear
  left_inv f := Hom.ext
    ((TensorGraphs.Object.homEquiv A.ordinary B.ordinary).symm_apply_apply f.underlying)
  right_inv f := linear_ext
    ((TensorGraphs.Object.homEquiv A.ordinary B.ordinary).apply_symm_apply f.underlying)

/-- Recover every diagram arrow, including the witnesses to the two squares
encoded by Part 2's primitive rule. -/
def homEquiv (A B : Object R σ) : Hom A B ≃ (A.assemble ⟶ B.assemble) :=
  (linearEquiv A B).trans (TensorDomainStructure.diagramHomEquiv A.assemble B.assemble).symm

/-- The comparison acts by the recovered carrier maps in every sort. -/
theorem homEquiv_onSort (f : Hom A B) (s : σ.SortType) :
    ((homEquiv A B f).val s).hom =
      (TensorGraphs.Object.assembleMap f.underlying).onSort s := rfl

/-- Agreement with the Part 2 forgetful map, independently of the displayed
factorization through each submodule. -/
theorem forget_homEquiv (f : Hom A B) :
    TensorDomainStructure.forgetHom (homEquiv A B f) =
      TensorGraphs.Object.assembleMap f.underlying := rfl

end SHIGURE.Reconstruction.TensorDomains.Object
