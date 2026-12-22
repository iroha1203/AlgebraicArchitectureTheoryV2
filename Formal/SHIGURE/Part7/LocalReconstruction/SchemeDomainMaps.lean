import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainMembership

/-! # Maps on submodule sections in Theorem 22.2a(1)

## Implementation notes

The two squares of Setting 10.1 act on a common section of the domain
sheaf. Evaluating them on an open transports both the input and its
partial value. Working with the induced map of the tensor sheaves covers
arbitrary sections, even when pure tensors of sections do not span.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies Opposite
open SHIGURE.TensorDomains (inputs Slot)

variable {X : Scheme.{u}} {σ : Signature.{u}} {A B : Tables X σ} (m : A ⟶ B)

/-- On each original sort, `linearEquiv` gives the linear map recovered
from the comparison graph on the chosen open. -/
theorem linear_equiv_on_sort_app (s : σ.SortType) (U : X.Opens) :
    (((linearEquiv A B m).base.hom.onSort s).val.app (op U)).hom =
      ModuleGraphs.Local.linear (component (m.hom.onSort (.inl s)) U) :=
  congrArg (fun f => (f.val.app (op U)).hom) (linearEquiv_onSort m s)

/-- The domain component of `linearEquiv` is the assembled map of the
witness sort of the expanded signature in Setting 10.1. -/
theorem linear_equiv_on_domain (d : Slot σ) :
    (linearEquiv A B m).onDomain d =
      (ModuleSheaf.assembly X).map (m.hom.onSort (.inr (.inr d))) := rfl

/-- The map on witnesses in `linearEquiv` evaluates to the linear map
of the given graph on each open, for relations and partial domains alike. -/
theorem linear_equiv_on_domain_app (d : Slot σ) (U : X.Opens) :
    (((linearEquiv A B m).onDomain d).val.app (op U)).hom =
      ModuleGraphs.Local.linear (component (m.hom.onSort (.inr (.inr d))) U) :=
  congrArg (fun f => (f.val.app (op U)).hom) (linear_equiv_on_domain m d)

/-- Theorem 22.2a(1) for membership. Every table comparison transports
a section of a relation or partial domain along the induced tensor map. -/
theorem map_member (d : Slot σ) (U : X.Opens)
    {x : (tensor A.obj (inputs σ d)).val.obj (op U)} (h : Member A.obj d U x) :
    Member B.obj d U ((tensorModulesMap (linearEquiv A B m).base.hom.onSort
      (inputs σ d)).app U x) := by
  obtain ⟨z, rfl⟩ := (member_iff A d U x).mp h
  exact (member_iff B d U _).mpr ⟨((linearEquiv A B m).onDomain d).app U z,
    congrArg (fun f => f.app U z) ((linearEquiv A B m).comm d)⟩

/-- Theorem 22.2a(1) for partial operations. The image of a graph entry
uses the same witness for the transported input and output in Setting 10.1. -/
theorem map_graph (p : σ.Partial) (U : X.Opens)
    {x : (tensor A.obj (inputs σ (.inr p))).val.obj (op U)}
    {y : (modules A.obj.carrier (.inl (σ.partialArity p).output)).val.obj (op U)}
    (h : Graph A.obj p U x y) :
    Graph B.obj p U ((tensorModulesMap (linearEquiv A B m).base.hom.onSort
      (inputs σ (.inr p))).app U x)
      (((linearEquiv A B m).base.hom.onSort (σ.partialArity p).output).app U y) := by
  obtain ⟨z, rfl, rfl⟩ := (graph_iff A p U x y).mp h
  exact (graph_iff B p U _ _).mpr ⟨((linearEquiv A B m).onDomain (.inr p)).app U z,
    congrArg (fun f => f.app U z) ((linearEquiv A B m).comm (.inr p)),
    congrArg (fun f => f.app U z) ((linearEquiv A B m).preserves p)⟩

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
