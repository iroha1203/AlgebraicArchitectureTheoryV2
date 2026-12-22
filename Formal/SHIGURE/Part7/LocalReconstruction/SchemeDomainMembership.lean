import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainReconstruction

/-! # Recovering the domain and graph on every open

## Implementation notes

The candidate input is a section of a tensor sheaf, with no choice of
expression as a sum of tensors of global sections. Membership is the
existence of a lift of its image in the auxiliary ambient sheaf. The
section tests make this lift unique, so the graph recovers exactly one
value at each member and no value elsewhere.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies Opposite
open SHIGURE.TensorDomains (inputs Slot)

variable {X : Scheme.{u}} {σ : Signature.{u}}

/-- Tensor of the original input sheaves, in the written order. -/
abbrev tensor (A : Entries X σ) (ss : List σ.SortType) :=
  tensorModules (fun s => modules A.carrier (.inl s)) ss

/-- The sections admitted as witnesses for one relation or domain. -/
abbrev witnesses (A : Entries X σ) (d : Slot σ) :=
  modules A.carrier (.inr (.inr d))

/-- Membership tested in the two graphs attached to a slot. -/
def Member (A : Entries X σ) (d : Slot σ) (U : X.Opens)
    (x : (tensor A (inputs σ d)).val.obj (op U)) : Prop :=
  ∃ z : (witnesses A d).val.obj (op U), (injection A d).app U z = (comparison A d).app U x

/-- A partial value must be read on the very same witness as its input. -/
def Graph (A : Entries X σ) (p : σ.Partial) (U : X.Opens)
    (x : (tensor A (inputs σ (.inr p))).val.obj (op U))
    (y : (modules A.carrier (.inl (σ.partialArity p).output)).val.obj (op U)) : Prop :=
  ∃ z : (witnesses A (.inr p)).val.obj (op U),
    (injection A (.inr p)).app U z = (comparison A (.inr p)).app U x ∧
    (output A p).app U z = y

variable (A : Tables X σ)

/-- Comparing the two images in the auxiliary sheaf recovers the actual
inclusion on sections, even when the frame is not the identity. -/
theorem witness_iff (d : Slot σ) (U : X.Opens) (z : (witnesses A.obj d).val.obj (op U))
    (x : (tensor A.obj (inputs σ d)).val.obj (op U)) :
    (injection A.obj d).app U z = (comparison A.obj d).app U x ↔
      (SHIGURE.TensorDomains.inclusion ((assembly X σ).obj A) d).app U z = x := by
  have e := congrArg (fun m => m.app U z)
    (SHIGURE.TensorDomains.inclusion_to_ambient ((assembly X σ).obj A) d)
  change (comparison A.obj d).app U
    ((SHIGURE.TensorDomains.inclusion ((assembly X σ).obj A) d).app U z) =
      (injection A.obj d).app U z at e
  rw [← e]
  exact (A.property d U).1.1.eq_iff

/-- The membership graph reads the image of the designated submodule. -/
theorem member_iff (d : Slot σ) (U : X.Opens) (x : (tensor A.obj (inputs σ d)).val.obj (op U)) :
    Member A.obj d U x ↔ ∃ z, (SHIGURE.TensorDomains.inclusion ((assembly X σ).obj A) d).app U z = x :=
  exists_congr fun z => witness_iff A d U z x

/-- The graph reads the actual partial map on that image. -/
theorem graph_iff (p : σ.Partial) (U : X.Opens)
    (x : (tensor A.obj (inputs σ (.inr p))).val.obj (op U))
    (y : (modules A.obj.carrier (.inl (σ.partialArity p).output)).val.obj (op U)) :
    Graph A.obj p U x y ↔ ∃ z,
      (SHIGURE.TensorDomains.inclusion ((assembly X σ).obj A) (.inr p)).app U z = x ∧
      (SHIGURE.TensorDomains.value ((assembly X σ).obj A).obj p).app U z = y :=
  exists_congr fun z => and_congr_left' (witness_iff A (.inr p) U z x)

/-- The domain of the recovered single-valued graph is exactly the
prescribed submodule, including on opens where it has no nonzero sections. -/
theorem domain_iff (p : σ.Partial) (U : X.Opens)
    (x : (tensor A.obj (inputs σ (.inr p))).val.obj (op U)) :
    Member A.obj (.inr p) U x ↔ ∃! y, Graph A.obj p U x y := by
  constructor
  · rintro ⟨z, h⟩
    refine ⟨_, ⟨z, h, rfl⟩, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    rw [(A.property (.inr p) U).2 (hw.trans h.symm)]
  · rintro ⟨_, ⟨z, h, _⟩, _⟩
    exact ⟨z, h⟩

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
