import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderAxes

/-! # Imposing the extra Law in Proposition 12.23

## Implementation notes

Use the presentation from Theorem 12.4 to keep its actual
deformation fiber. The target is the polynomial algebra itself,
so the comparison acts on algebra maps by precomposition.
-/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open FirstOrder FirstOrder.Axes Jet
open scoped Polynomial
variable (k : Type u) [Field k]

/-- The union of the two axes with the presentation of Theorem 12.4. -/
abbrev Plane := MvPolynomial (Fin 2) k ⧸ equations k

/-- The original coordinate functions on the union. -/
def coordinate (i : Fin 2) : Plane k :=
  Ideal.Quotient.mk (equations k) (MvPolynomial.X i)

/-- Set the second coordinate to zero, retaining the first as an
indeterminate of the ordinary polynomial algebra. -/
def impose : Plane k →ₐ[k] k[X] :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![Polynomial.X, 0]) (by
    suffices h : equations k ≤ RingHom.ker
        (MvPolynomial.aeval (R := k) ![(Polynomial.X : k[X]), 0]) from fun _ ha => h ha
    apply Ideal.span_le.mpr
    rintro _ ⟨_,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    simp [law])

/-- The first coordinate is unchanged. -/
theorem first : impose k (coordinate k 0) = Polynomial.X := MvPolynomial.aeval_X _ _

/-- The second coordinate realizes the new Law. -/
theorem second : impose k (coordinate k 1) = 0 := MvPolynomial.aeval_X _ _

/-- Equality of maps can be checked on the two original coordinates. -/
theorem ext {B : Type v} [CommRing B] [Algebra k B] {f g : Plane k →ₐ[k] B}
    (h : ∀ i, f (coordinate k i) = g (coordinate k i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

end SHIGURE.AxisLaw
