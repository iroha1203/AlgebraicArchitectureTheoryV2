import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleOpen
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Locally constant ring sections on the open site (Example 12.14)

## Implementation notes

Use continuous maps to a discrete target so that the standard gluing
theorem applies to all open covers. Using one copy of the coefficient
ring per open would give incorrect sections on disconnected opens and
on the empty triple overlap.
-/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable (R : Type) [CommRing R] [TopologicalSpace R] [DiscreteTopology R]

/-- Continuous functions into the discrete coefficient ring. -/
def sections : (Opens Point)ᵒᵖ ⥤ CommRingCat :=
  TopCat.presheafToTopCommRing (TopCat.of Point) (TopCommRingCat.of R)

/-- Gluing holds for arbitrary open covers on the site. -/
theorem sheaf : Presheaf.IsSheaf J (sections R ⋙ forget CommRingCat) :=
  (TopCat.sheafToTop (X := TopCat.of Point) (TopCat.of R)).2

variable {R} {A B : Opens Point}

/-- The underlying function of a section. -/
def value (f : (sections R).obj (op A)) : A → R := f.hom

/-- These functions are locally constant. -/
theorem locally (f : (sections R).obj (op A)) : IsLocallyConstant (value f) :=
  (IsLocallyConstant.iff_continuous _).mpr f.hom.continuous

/-- Evaluation detects equality of sections. -/
theorem ext {f g : (sections R).obj (op A)} (h : ∀ x, value f x = value g x) : f = g :=
  TopCat.ext h

/-- A constant section on any open. -/
def const (A : Opens Point) : R →+* (sections R).obj (op A) where
  toFun r := TopCat.ofHom (ContinuousMap.const A r)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Actual restriction of a constant. -/
theorem cut (i : B ⟶ A) (r : R) :
    (sections R).map i.op (const A r) = const B r := rfl

end SHIGURE.Triangle
