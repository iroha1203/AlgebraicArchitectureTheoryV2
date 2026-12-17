import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSheaf
import Mathlib.RingTheory.Ideal.Operations

/-! # Products and the square of an ideal sheaf in (12.6) -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)

/-- Ordinary finite sums of products on one domain, before local generation. -/
def products : Ideals O where
  atObj X := A.atObj X * A.atObj X
  stable {X Y} f := by
    have e : A.atObj X * A.atObj X ≤
        Ideal.comap (O.map f).hom (A.atObj Y * A.atObj Y) := by
      refine Ideal.mul_le.mpr fun a ha b hb => ?_
      change (O.map f).hom (a*b) ∈ A.atObj Y * A.atObj Y
      rw [map_mul]
      exact Ideal.mul_mem_mul (A.stable f ha) (A.stable f hb)
    exact fun {_} hx => e hx

/-- The ideal of sections locally given by those sums of products. -/
def square : Ideals O := A.products.close J

/-- A product of two sections on the domain is already in the square. -/
theorem product_mem {a b : O.obj X} (ha : a ∈ A.atObj X) (hb : b ∈ A.atObj X) :
    a * b ∈ (A.square J).atObj X :=
  A.products.le_close J X (Ideal.mul_mem_mul ha hb)

/-- The square of an ideal sheaf is contained in that ideal sheaf. -/
theorem square_le (h : A.Local J) (X : Cᵒᵖ) : (A.square J).atObj X ≤ A.atObj X :=
  A.products.least J h (fun _ => Ideal.mul_le_left) X

end Ideals

end SHIGURE.Conormal
