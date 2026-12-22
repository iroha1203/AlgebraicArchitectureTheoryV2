import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsInclusion
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorMaps

/-! # Reading submodules from the section graphs of Theorem 22.2a(1)

## Implementation notes

Use the expanded signature of Setting 10.1. The supplied graphs give the
input comparison, the unary embedding and the partial value by linear
extension on the actual sheaf tensors. Check bijectivity and injectivity
on the sections of every open. No trivialization of any sheaf is supplied.
In particular, on a non-affine open one cannot replace sections of the
sheaf tensor by a tensor product of the modules of sections.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded inputs Slot)

variable {X : Scheme.{u}} {σ : Signature.{u}}

/-- The graphs of all primitive declarations, including both auxiliary sorts. -/
abbrev Entries (X : Scheme.{u}) (σ : Signature.{u}) := TensorTables X (expanded σ)

/-- Recover the map from the tensor of the original input sheaves using the
graph at the first auxiliary operation for this declaration. -/
def comparison (A : Entries X σ) (d : Slot σ) :
    tensorModules (fun s => modules A.carrier (.inl s)) (inputs σ d) ⟶
      modules A.carrier (.inr (.inl d)) :=
  (tensorModulesReindexIso Sum.inl (modules A.carrier) (inputs σ d)).hom ≫
    assembleOperation A.quasi (A.total (.inr (.inl d)))

/-- The unary graph taking a proposed domain section to the ambient sheaf. -/
def injection (A : Entries X σ) (d : Slot σ) :
    modules A.carrier (.inr (.inr d)) ⟶ modules A.carrier (.inr (.inl d)) :=
  (tensorModuleRightUnit _).inv ≫ assembleOperation A.quasi (A.total (.inr (.inr (.inl d))))

/-- Recover a value on the domain itself. Its graph has no extra values
on the complement of the domain in the ambient tensor. -/
def output (A : Entries X σ) (p : σ.Partial) :
    modules A.carrier (.inr (.inr (.inr p))) ⟶
      modules A.carrier (.inl (σ.partialArity p).output) :=
  (tensorModuleRightUnit _).inv ≫ assembleOperation A.quasi (A.total (.inr (.inr (.inr p))))

/-- The additional tests of Setting 10.1 use only the section maps
constructed from the three kinds of primitive operation graphs. -/
def tests (X : Scheme.{u}) (σ : Signature.{u}) : ObjectProperty (Entries X σ) :=
  fun A => ∀ d U, Function.Bijective ((comparison A d).app U) ∧
    Function.Injective ((injection A d).app U)

/-- A morphism of module sheaves is invertible exactly when its maps
on sections are bijective. -/
theorem bijective_iff {M N : X.Modules} (h : M ⟶ N) :
    (∀ U, Function.Bijective (h.app U)) ↔ IsIso h := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  exact forall_congr' fun U => (ConcreteCategory.isIso_iff_bijective (h.app U)).symm

/-- The injectivity condition detects the actual monomorphism of sheaves. -/
theorem injective_iff {M N : X.Modules} (h : M ⟶ N) :
    (∀ U, Function.Injective (h.app U)) ↔ Mono h := by
  refine ⟨fun a => ⟨?_⟩, fun _ U => TensorMono.sections_injective h U⟩
  intro K f g e
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  exact a U (CategoryTheory.congr_fun (congrArg (fun t => t.app U) e) x)

/-- The specified domain sections are the sections of the original
submodule presentation when the graphs are assembled. -/
theorem tests_iff (A : Entries X σ) :
    tests X σ A ↔ SHIGURE.TensorDomains.valid σ X A.assemble := by
  refine forall_congr' fun d => ?_
  exact forall_and.trans (and_congr (bijective_iff (comparison A d))
    (injective_iff (injection A d)))

/-- A proposed presentation read on all opens passes precisely when its
input comparison and domain inclusion satisfy Setting 10.1. -/
theorem tests_read (M : SHIGURE.TensorDomains.Presentation X σ) :
    tests X σ (TensorTables.read M) ↔ SHIGURE.TensorDomains.valid σ X M := by
  rw [tests_iff, TensorTables.assemble_read]

/-- Coordinates for the input comparison on an assembled diagram. -/
theorem comparison_eq (A : Entries X σ) (d : Slot σ) :
    comparison A d = SHIGURE.TensorDomains.frame A.assemble d := rfl

/-- On assembly the unary graph is the given map into the auxiliary sort. -/
theorem injection_eq (A : Entries X σ) (d : Slot σ) :
    injection A d = SHIGURE.TensorDomains.embed A.assemble d := rfl

/-- The last unary graph gives the linear map on the original domain. -/
theorem output_eq (A : Entries X σ) (p : σ.Partial) :
    output A p = SHIGURE.TensorDomains.value A.assemble p := rfl

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
