import Formal.SHIGURE.Part4.DoubleDescent.TensorBridgeEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsFamily
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueRestricted

/-!
# Supported tensor equations and submodule inclusions of Setting 10.1

## Implementation notes

Each family is written in the selected signature of its dependency closure.
The ambient tensor copies are the same ones used in coefficient descent.
When reading a smaller context, rebuild those copies from the retained
fields. Their identification with the original copies is an isomorphism.
-/

noncomputable section
namespace SHIGURE.TensorSupport
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext DeclarationContext.Selected DeclFields TensorDecl TensorBridge

universe u v
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S : Scheme.{u}}
  {k : Type u} [CommRing k]

/-- A system of written equations and submodule inclusions on their joint support. -/
structure Written (k : Type u) [CommRing k] (P : PrimitivePresentation.{u}) where
  /-- References, including any specified witness declarations. -/
  refs : Set (Declaration P)
  /-- Equations on the operation and domain symbols of the supported structure. -/
  equations : AffineLawPresentation k (TensorDomains.expanded (signature (closure refs)))
  /-- Names indexing the inclusion requirements. -/
  index : Type u
  /-- Both submodules in a clause have exactly the same ordered input tensor. -/
  clauses : index → DomainLaws.Clause (signature (closure refs))

/-- Lift the given isomorphism of fields to the coefficient presentation. -/
def liftIso {A B : LocalData S U} (e : A ≅ B) : realize A ≅ realize B :=
  letI := fields_isEquivalence S U
  (fields S U).preimageIso (eqToIso (decompose_realize A) ≪≫ e ≪≫
    (eqToIso (decompose_realize B)).symm)

/-- Restrict to the retained declarations and rebuild the actual tensor presentation. -/
def reduct (h : V ≤ U) (X : Whole S U) : Whole S V :=
  realize ((res (rules S P) h).obj (decompose X))

variable (b : S ⟶ Spec (CommRingCat.of k))

/-- Use exactly the equations and subobjects tested in coefficient descent. -/
def condition (L : Written k P) : Condition (rules S P) where
  refs := L.refs
  test A := DomainLaws.laws L.equations L.clauses b (realize A)
  invariant e := DomainLaws.laws_of_iso _ _ b (liftIso e)

/-- Evaluating on a whole structure reduces to the same written test on its reduct. -/
theorem test_reduct (L : Written k P) (h : closure L.refs ≤ U) (X : Whole S U) :
    (condition b L).test ((res (rules S P) h).obj (decompose X)) ↔
      DomainLaws.laws L.equations L.clauses b (reduct h X) := Iff.rfl

/-- At the full support there is no change of semantics. -/
theorem test_whole (L : Written k P) (X : Whole S (closure L.refs)) :
    (condition b L).test (decompose X) ↔ DomainLaws.laws L.equations L.clauses b X :=
  ⟨DomainLaws.laws_of_iso _ _ b (realizeIso X),
    DomainLaws.laws_of_iso _ _ b (realizeIso X).symm⟩

end SHIGURE.TensorSupport
