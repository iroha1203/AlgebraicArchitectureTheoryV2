import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverMaps

/-!
# Inclusion Laws for tensor relations and domains in Setting 10.1

## Implementation notes

The input list is shared by both sides of a Law. Reindexing along a
proof that a slot has that list identifies the ambient modules without
identifying the domain declarations. We compare the actual monomorphisms
in the mathlib subobject lattice, so a Law does not specify a factor map.
-/

noncomputable section
namespace SHIGURE.DomainLaws
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
open TensorDomains
universe u v
variable {sig : Signature.{u}} {X Y : Scheme.{u}} {ss : List sig.SortType}

/-- A relation or partial operation with exactly the indicated input list. -/
abbrev At (sig : Signature.{u}) (ss : List sig.SortType) :=
  {d : Slot sig // inputs sig d = ss}

/-- Read the designated inclusion in the common ambient tensor. -/
def arrow (A : TensorDomains.Model X sig) (d : At sig ss) :
    domain A.obj d.val ⟶ tensorModules (carrier A.obj) ss :=
  inclusion A d.val ≫ eqToHom (congrArg (tensorModules (carrier A.obj)) d.property)

/-- Restating the input list preserves monicity. -/
instance arrow_mono (A : TensorDomains.Model X sig) (d : At sig ss) :
    Mono (arrow A d) := by
  unfold arrow
  infer_instance

/-- A single inclusion Law, with two declarations in one tensor. -/
abbrev Clause (sig : Signature.{u}) :=
  Σ ss : List sig.SortType, At sig ss × At sig ss

/-- Satisfaction means inclusion of the designated submodules. -/
def Holds (A : TensorDomains.Model X sig) (c : Clause sig) : Prop :=
  Subobject.mk (arrow A c.2.1) ≤ Subobject.mk (arrow A c.2.2)

/-- The criterion of Theorem 10.3 on the ordinary quotient sheaf. -/
theorem holds_iff (A : TensorDomains.Model X sig) (c : Clause sig) :
    Holds A c ↔ arrow A c.2.1 ≫ cokernel.π (arrow A c.2.2) = 0 :=
  TensorMono.subobject_iff _ _

/-- A Law is equivalent to the ordinary domain factorization. -/
theorem holds_iff_factor (A : TensorDomains.Model X sig) (c : Clause sig) :
    Holds A c ↔ ∃ g, g ≫ arrow A c.2.2 = arrow A c.2.1 :=
  (holds_iff A c).trans (TensorMono.factor_iff _ _).symm

/-- On a flat pullback both sides are compared over the same tensor. -/
theorem pull_arrow (f : Y ⟶ X) [Flat f] (A : TensorDomains.Model X sig) (d : At sig ss) :
    (DomainCover.domainIso f A.obj d.val).hom ≫ arrow ((DomainCover.pull sig f).obj A) d =
      (Scheme.Modules.pullback f).map (arrow A d) ≫
        (tensorModulesPullbackIso f (carrier A.obj)
          (fun s => A.obj.property (Sum.inl s)) ss).hom := by
  rcases d with ⟨d, rfl⟩
  simp only [arrow, eqToHom_refl, Category.comp_id]
  exact DomainCover.pull_inclusion f A d

end SHIGURE.DomainLaws
