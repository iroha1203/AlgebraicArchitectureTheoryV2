import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleGenerated

/-! # The square of a constant residual ideal (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CommRing S] [TopologicalSpace S] [DiscreteTopology S] {A B : Opens Point}
open Conormal

/-- The ideal of products is the span of the squared residual on every open. -/
theorem products_eq (r : R) :
    ((law r).generated J).products = (law (r * r)).span := by
  have h : ((law r).generated J).products.atObj = (law (r * r)).span.atObj := by
    funext X
    change ((law r).generated J).atObj (op X.unop) *
      ((law r).generated J).atObj (op X.unop) = Ideal.span {const X.unop (r * r)}
    rw [generated_eq,Ideal.span_singleton_mul_span_singleton,map_mul]
  exact (by
    generalize ((law r).generated J).products = L at *
    generalize (law (r * r)).span = M at *
    cases L
    cases M
    cases h
    rfl)

/-- Local generation after taking products therefore gives the
ideal sheaf of the squared residual. -/
theorem square_eq (r : R) :
    ((law r).generated J).square J = (law (r * r)).generated J := by
  rw [Ideals.square,products_eq]
  rfl

end SHIGURE.Triangle
