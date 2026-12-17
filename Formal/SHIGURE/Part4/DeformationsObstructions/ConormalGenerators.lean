import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.RingTheory.Ideal.Maps

/-! # Restriction of primitive residuals in Section 12.7

## Implementation notes

Residuals need only be stable under restriction. Passing immediately
to an ideal of global values would discard local laws. The stable
families below need not satisfy descent until local generation is applied.
-/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})
  {X Y : Cᵒᵖ}

/-- Residual values of the primitive laws available on each domain. -/
structure Residuals where
  /-- All the given local residuals, before taking finite linear combinations. -/
  values : ∀ X, Set (O.obj X)
  /-- The restriction of each given value is a residual on the smaller domain. -/
  stable : ∀ {X Y} (f : X ⟶ Y) {x}, x ∈ values X → O.map f x ∈ values Y

/-- A family of ideals with restriction maps inherited from the ambient ring. -/
structure Ideals where
  /-- The ideal at the indicated object. -/
  atObj : ∀ X, Ideal (O.obj X)
  /-- Restricting an ideal section produces another ideal section. -/
  stable : ∀ {X Y} (f : X ⟶ Y) {x}, x ∈ atObj X → O.map f x ∈ atObj Y

variable {O}

/-- First take ordinary finite linear combinations of the residuals. -/
def Residuals.span (r : Residuals O) : Ideals O where
  atObj X := Ideal.span (r.values X)
  stable {X Y} f := by
    have h : Ideal.span (r.values X) ≤
        Ideal.comap (O.map f).hom (Ideal.span (r.values Y)) :=
      Ideal.span_le.mpr fun _ hx => Ideal.subset_span (r.stable f hx)
    exact fun {_} hx => h hx

namespace Ideals
variable (A : Ideals O)

/-- The inclusion into the underlying presheaf of sets. -/
def sections : Subfunctor (O ⋙ forget CommRingCat) where
  obj X := (A.atObj X : Set (O.obj X))
  map f := fun _ h => A.stable f h

/-- The sieve on which the given section takes values in this ideal. -/
def locus (x : O.obj X) : Sieve X.unop := A.sections.sieveOfSection (U := X) x

/-- Membership in the sieve tests the actual restricted value. -/
theorem locus_iff (x : O.obj X) {Z : C} (f : Z ⟶ X.unop) :
    A.locus x f ↔ O.map f.op x ∈ A.atObj (op Z) := Iff.rfl

end Ideals

end SHIGURE.Conormal
