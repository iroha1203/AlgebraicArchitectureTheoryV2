import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionPair
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionCorrections
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBiMap

/-! # Comparison of specified obstructions in Theorem 12.16(4) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι]
open scoped DualNumber
variable {κ : Type u} [Fintype κ] (U : Generators k A κ)
  (u v w : Tangent S) (a b d : Tangent U)
  (h : direction S u = direction U a) (j : direction S v = direction U b)
  (l : direction S w = direction U d)

omit [IsScalarTower k A k] in
/-- Comparing based points reduces to equality of the algebra maps. -/
theorem Based.same {B : Type u} [CommRing B] [Algebra k B] {L : TopLine k B}
    {p q : Based L A} (e : p.point = q.point) : p = q := by
  cases p
  cases q
  cases e
  rfl

include h j in
/-- The mixed classes correspond by the comparison of Lemma C.1. -/
theorem compare_mixed :
    Based.compare U S (mixed S u v) = mixed U a b := by
  rw [mixed_apply,mixed_apply,binary_class,binary_class,Based.compare_specified,
    Based.same (binary_same S U u v a b h j)]

/-- Equality of the full lower point is sufficient for the comparison of
the residual classes, even before passing to the final quotient. -/
theorem compare_residual (c : Corrections S u v w) (e : Corrections U a b d)
    (he : c.lower.point = e.lower.point) :
    Based.compare U S (classOf S c.residual) = classOf U e.residual := by
  rw [c.residual_class,e.residual_class,Based.compare_specified,Based.same he]

end SHIGURE.Mixed
