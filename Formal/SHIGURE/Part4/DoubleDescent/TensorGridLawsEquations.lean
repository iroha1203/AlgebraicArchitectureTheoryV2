import Formal.SHIGURE.Part4.DoubleDescent.TensorSupportComparison
import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisCover

/-! # Flat detection of supported tensor Laws in Theorem 10.6

## Implementation notes

The written test rebuilds the input tensors on its closed support.
Compare it to the retained version through the declaration fields.
This lets the exchange with flat pullback act on the inclusion and
the value together before applying coefficient descent.
-/

noncomputable section
namespace SHIGURE.TensorSupport
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext DeclarationContext.Selected DeclFields TensorBridge DomainCover
universe u v w t a b d
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {k : Type u} [CommRing k] {J : Type w} (C : FppfCover.{u,v} S)
  (c : S ⟶ Spec (CommRingCat.of k))
attribute [local instance] TensorAxis.flat_member

/-- The equations and submodule inclusions agree for either presentation of the support. -/
theorem test_keep (L : Written k P) (h : closure L.refs ≤ U) (A : Whole S U) :
    DomainLaws.laws L.equations L.clauses c (reduct h A) ↔
      DomainLaws.laws L.equations L.clauses c ((keep h S).obj A) := by
  rw [← test_whole c L ((keep h S).obj A), decompose_keep]
  exact Iff.rfl

/-- The actual supported Laws of Setting 10.1 are detected on the coefficient charts. -/
theorem satisfies_iff_fppf (L : J → Written k P) (A : Whole S U) :
    satisfies c L U A ↔ ∀ a, satisfies (C.f a ≫ c) L U
      ((pull (signature U) (C.f a)).obj A) := by
  constructor
  · intro e a j h
    apply (test_keep _ (L j) h _).mpr
    apply DomainLaws.laws_of_iso _ _ _ ((TensorAxis.exchange (C.f a) h).app A)
    exact (DomainLaws.laws_iff _ _ c C ((keep h S).obj A)).mp
      ((test_keep c (L j) h A).mp (e j h)) a
  · intro e j h
    apply (test_keep c (L j) h A).mpr
    apply (DomainLaws.laws_iff _ _ c C ((keep h S).obj A)).mpr
    intro a
    exact DomainLaws.laws_of_iso _ _ _ ((TensorAxis.exchange (C.f a) h).app A).symm
      ((test_keep _ (L j) h _).mp (e a j h))

end SHIGURE.TensorSupport
