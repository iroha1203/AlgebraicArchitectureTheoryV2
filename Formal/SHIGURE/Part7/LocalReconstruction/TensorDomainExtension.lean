import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainCategory
import Formal.SHIGURE.Part7.LocalReconstruction.TensorSubmoduleChange
import Formal.SHIGURE.Part7.LocalReconstruction.SubmoduleFlat

/-! # Admissible scalar changes for diagrams of tensor submodules

## Implementation notes

Theorem 22.2a(1) distinguishes a flat change of coefficients, which preserves
every inclusion, from a split inclusion, which survives every coefficient map.
Part 2 can also extend a relation merely by its image. Hence forming the
partial-value graphs below requires injectivity on the partial domains of the
one map being used. Requiring injectivity after all possible changes would
exclude the admissible flat changes of a nonsplit domain.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure
open scoped TensorProduct

variable {R : Type u} [CommRing R] {σ : Signature.{u}}

/-- Independent entry for a declared relation of a Part 2 diagram. -/
abbrev relTable (A : Diagrams R σ) (r : σ.Rel) := DomainTables.read (A.rel r)

/-- The graph on the actual partial domain of a Part 2 diagram. -/
abbrev opTable (A : Diagrams R σ) (p : σ.Partial) :=
  PartialTables.read (A.dom p) (A.partialValue p)

/-- The mode of Theorem 22.2a(1) in which all specified inclusions split.
No choice of a retraction is attached to a diagram. -/
def Split (A : Diagrams R σ) : Prop :=
  (∀ r, (relTable A r).Split) ∧ ∀ p, (opTable A p).domain.Split

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Injectivity needed at this single coefficient map to define each partial graph
on the changed domain. -/
def Allows (A : Diagrams R σ) : Prop := ∀ p, (opTable A p).domain.Admits S

/-- Both kinds of original inclusions are preserved as monomorphisms. -/
def Keeps (A : Diagrams R σ) : Prop :=
  (∀ r, (relTable A r).Admits S) ∧ Allows S A

/-- Under Setting 10.1 flatness suffices for every diagram. -/
theorem flat [Module.Flat R S] (A : Diagrams R σ) : Keeps S A :=
  ⟨fun r => (relTable A r).admits_flat S, fun p => (opTable A p).domain.admits_flat S⟩

/-- All coefficient maps preserve the indicated inclusions in split mode. -/
theorem Split.keeps {A : Diagrams R σ} (h : Split A) : Keeps S A :=
  ⟨fun r => (h.1 r).admits S, fun p => (h.2 p).admits S⟩

/-- The Part 2 predicate asks for the partial-domain test at every algebra. -/
theorem universal_iff (A : Diagrams R σ) :
    A.AdmitsBaseChange ↔ ∀ (T : Type u) [CommRing T] [Algebra R T], Allows T A :=
  ⟨fun h T _ _ p => h p T, fun h p T _ _ => h T p⟩

/-- Split diagrams meet Part 2's uniform partial-domain hypothesis. -/
theorem Split.universal {A : Diagrams R σ} (h : Split A) : A.AdmitsBaseChange :=
  (universal_iff A).mpr fun T _ _ => (h.keeps T).2

/-- Extend the ordinary tensor structure and test membership and partial
values using scalar extension of their original independent tables. -/
def change (A : Diagrams R σ) (h : Allows S A) : Diagrams S σ where
  toTensorStructure := extendStructure R S A.toTensorStructure
  rel r := (relation A.carrier (σ.relInputs r) S (relTable A r)).native
  dom p := (relation A.carrier (σ.partialArity p).inputs S (opTable A p).domain).native
  partialValue p := (operation A.carrier (σ.partialArity p).inputs S (opTable A p) (h p)).value

/-- The membership graph of the changed relation is the actual scalar image. -/
theorem relTable_change (A : Diagrams R σ) (h : Allows S A) (r : σ.Rel) :
    relTable (change S A h) r = relation A.carrier (σ.relInputs r) S (relTable A r) :=
  DomainTables.read_native _

/-- Re-reading the changed operation retains the full extended graph. -/
theorem opTable_change (A : Diagrams R σ) (h : Allows S A) (p : σ.Partial) :
    opTable (change S A h) p =
      operation A.carrier (σ.partialArity p).inputs S (opTable A p) (h p) :=
  PartialTables.read_value (operation A.carrier (σ.partialArity p).inputs S (opTable A p) (h p))

/-- A preserved relation inclusion identifies its scalar tensor with the
actual relation in the extended diagram. -/
def Keeps.relEquiv {A : Diagrams R σ} (h : Keeps S A) (r : σ.Rel) :
    S ⊗[R] (A.rel r) ≃ₗ[S] (change S A h.2).rel r :=
  (relTable A r).domainEquiv S (inputTensorBaseChange R A.carrier S _) (h.1 r)

/-- The changed domain is the scalar extension of the original submodule. -/
def Allows.domEquiv {A : Diagrams R σ} (h : Allows S A) (p : σ.Partial) :
    S ⊗[R] (A.dom p) ≃ₗ[S] (change S A h).dom p :=
  (opTable A p).domain.domainEquiv S (inputTensorBaseChange R A.carrier S _) (h p)

/-- The changed graph gives exactly scalar extension of the defined value
on the whole tensor of the domain, including sums of generators. -/
theorem partial_apply {A : Diagrams R σ} (h : Allows S A) (p : σ.Partial)
    (z : S ⊗[R] (A.dom p)) :
    (change S A h).partialValue p (h.domEquiv S p z) = (A.partialValue p).baseChange S z := by
  have a := (opTable A p).value_change S (inputTensorBaseChange R A.carrier S _)
    (LinearEquiv.refl S _) (h p) z
  change _ = (opTable A p).value.baseChange S z at a
  exact a.trans (congrArg
    (fun f : A.dom p →ₗ[R] A.carrier (σ.partialArity p).output => f.baseChange S z)
    (PartialTables.value_read (A.dom p) (A.partialValue p)))

/-- The changed membership tables of a native diagram still have their exact
submodule descriptions. -/
theorem change_rel (A : Diagrams R σ) (h : Allows S A) (r : σ.Rel) :
    (change S A h).rel r = extendedDomain S (A.rel r).subtype := rfl

/-- The partial domain remains the image of the actual scalar-extended inclusion. -/
theorem change_dom (A : Diagrams R σ) (h : Allows S A) (p : σ.Partial) :
    (change S A h).dom p = extendedDomain S (A.dom p).subtype := rfl

/-- On universally preserved domains the construction agrees with the Part 2
extension in all fields. -/
theorem change_eq (A : Diagrams R σ) (a : A.AdmitsBaseChange) :
    change S A (fun p => a p S) = TensorDomainStructure.extend S A a := by
  have hv : (change S A (fun p => a p S)).partialValue =
      (TensorDomainStructure.extend S A a).partialValue := by
    funext p
    apply LinearMap.ext
    intro x
    have h : Allows S A := fun q => a q S
    obtain ⟨z, rfl⟩ := (h.domEquiv S p).surjective x
    exact (partial_apply S h p z).trans
      (extendTypedPartial_apply (A.dom p).subtype (A.partialValue p) (a p) z).symm
  exact congrArg (fun v : (p : σ.Partial) →
      extendedDomain S (A.dom p).subtype →ₗ[S] extendCarriers R A.carrier S (σ.partialArity p).output =>
    (⟨extendStructure R S A.toTensorStructure, fun r => extendedDomain S (A.rel r).subtype,
      fun p => extendedDomain S (A.dom p).subtype, v⟩ : Diagrams S σ)) hv

/-- Split inclusions in the scalar extension are available again for arbitrary
further coefficient maps. -/
theorem Split.change {A : Diagrams R σ} (h : Split A) :
    Split (change S A (h.keeps S).2) :=
  ⟨fun r => (h.1 r).change S (inputTensorBaseChange R A.carrier S _),
   fun p => (h.2 p).change S (inputTensorBaseChange R A.carrier S _)⟩

end SHIGURE.Reconstruction.TensorDomains.Extension
