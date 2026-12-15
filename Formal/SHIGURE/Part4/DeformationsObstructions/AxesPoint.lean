import Formal.SHIGURE.Part4.DeformationsObstructions.CrossSufficient
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# The classical point of a self-intersection (Example 12.10)

Implementation notes. Use the same one-element list as the Koszul
resolution of Lemma C.3. Evaluation at zero recovers the residue field.
-/

noncomputable section
namespace SHIGURE.LawIntersection.Axes
open Polynomial CategoryTheory DerivedTensor

universe u
variable (k : Type u) [Field k]

/-- The ideal (t) in the univariate polynomial ring. -/
abbrev origin : Ideal k[X] := Ideal.ofList [(X : k[X])]

/-- The one-element list presents precisely the coordinate ideal. -/
theorem origin_eq : origin k = Ideal.span {(X : k[X])} := by
  simp [origin, Ideal.ofList]

/-- The quotient is the residue field via evaluation at zero. -/
def residue : (k[X] ⧸ origin k) ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k (J := Ideal.span {(X : k[X]) - C 0}) (by
    simp)).trans (quotientSpanXSubCAlgEquiv 0)

/-- The classical self-intersection is the same point. -/
def point : (k[X] ⧸ (origin k ⊔ origin k)) ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k (sup_idem (origin k))).trans
    (residue k)

/-- The point of the classical intersection evaluates t to zero. -/
theorem point_mk (p : k[X]) :
    point k (Ideal.Quotient.mk _ p) = p.eval 0 := by
  simp [point, residue]

end SHIGURE.LawIntersection.Axes
