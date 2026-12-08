import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveComparisons
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! # The strict two-endpoint fiber of the primitive sheaf change groupoid

## Implementation notes

Theorem 7.6 fixes both models by equality and both comparison components by
identity. Mathlib's `Functor.Fiber` records these conditions as object
equalities and identity lifts. The readout uses the equalities to transport
the source and target of the original Hom. An isomorphism-based two-fiber
would retain chosen endpoint identifications and require a strictification
to recover this literal fiber.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange

open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {i : Interpretation S T}

/-- The actual strict fiber of the two-endpoint projection. Morphisms lie over the identity pair. -/
abbrev StrictEndpointFiber (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T) :=
  (endpoints X i).Fiber (Core.mk A, Core.mk B)

variable {A : LocallyFreePolynomialModels X S} {B : LocallyFreePolynomialModels X T}

/-- An arbitrary original Hom defines a primitive change over the exact two endpoints. -/
def strictEndpointObject (h : A ⟶ (interpretationPullbackFunctor i).obj B) :
    StrictEndpointFiber i A B :=
  ⟨⟨A, B, PrimitiveStateMap.ofHom h⟩, rfl⟩

/-- Read the actual Hom using the strict equalities of the original models. -/
def strictEndpointHom (M : StrictEndpointFiber i A B) :
    A ⟶ (interpretationPullbackFunctor i).obj B :=
  eqToHom (congrArg (fun p => p.1.of) M.2).symm ≫ M.1.state.toHom ≫
    (interpretationPullbackFunctor i).map (eqToHom (congrArg (fun p => p.2.of) M.2))

/-- Reading a primitive change already over the strict endpoint models retains the whole Hom. -/
theorem strictEndpointHom_ofState (h : PrimitiveStateMap i A B) :
    strictEndpointHom (⟨⟨A, B, h⟩, rfl⟩ : StrictEndpointFiber i A B) = h.toHom := by
  change (𝟙 A) ≫ h.toHom ≫ (interpretationPullbackFunctor i).map (𝟙 B) = h.toHom
  have compIdentity := (congrArg (fun k => h.toHom ≫ k)
    ((interpretationPullbackFunctor (X := X) i).map_id B)).trans (Category.comp_id h.toHom)
  exact (congrArg (fun k => (𝟙 A) ≫ k) compIdentity).trans (Category.id_comp _)

/-- Reading an inserted object normalizes to the supplied native Hom. -/
@[simp] theorem strictEndpointHom_strictEndpointObject
    (h : A ⟶ (interpretationPullbackFunctor i).obj B) :
    strictEndpointHom (strictEndpointObject h) = h :=
  (strictEndpointHom_ofState (PrimitiveStateMap.ofHom h)).trans (PrimitiveStateMap.toHom_ofHom h)

/-- Reinserting a readout normalizes to the supplied strict fiber object. -/
@[simp] theorem strictEndpointObject_strictEndpointHom (M : StrictEndpointFiber i A B) :
    strictEndpointObject (strictEndpointHom M) = M := by
  rcases M with ⟨⟨A', B', h⟩, fixed⟩
  have left : A' = A := congrArg (fun p => p.1.of) fixed
  have right : B' = B := congrArg (fun p => p.2.of) fixed
  subst A'
  subst B'
  apply Subtype.ext
  change PrimitiveSheafChange.mk A B (PrimitiveStateMap.ofHom
    (strictEndpointHom (⟨⟨A, B, h⟩, rfl⟩ : StrictEndpointFiber i A B))) = _
  rw [strictEndpointHom_ofState, PrimitiveStateMap.ofHom_toHom]

/-- The strict fiber objects recover the entire original Hom set by mutually inverse maps. -/
def strictEndpointHomEquiv (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X S) (B : LocallyFreePolynomialModels X T) :
    StrictEndpointFiber i A B ≃ (A ⟶ (interpretationPullbackFunctor i).obj B) where
  toFun := strictEndpointHom
  invFun := strictEndpointObject
  left_inv := strictEndpointObject_strictEndpointHom
  right_inv := strictEndpointHom_strictEndpointObject

/-- The sort projection of an inserted strict object normalizes to the supplied Hom's map. -/
@[simp] theorem strictEndpointObject_onSort (h : A ⟶ (interpretationPullbackFunctor i).obj B) (s) :
    (strictEndpointObject h).1.state.onSort s = h.onSort s := rfl

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange
