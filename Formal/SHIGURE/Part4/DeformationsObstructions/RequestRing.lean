import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRelative
import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual

/-! # The relative presentation used in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

/-- The ideal of the actual equations over the demand base. -/
def relations := Ideal.span (Set.range (relative F))

/-- Coordinate ring over the prescribed variables. -/
abbrev Ring := MvPolynomial Z (MvPolynomial T k) ⧸ relations F

/-- The polynomial presentation underlying the comparison of residuals. -/
abbrev presentation := SquareZero.quotientGenerators (relations F)

/-- The image of an internal variable. -/
def coordinate (j : Z) : Ring F := Ideal.Quotient.mk (relations F) (X j)

/-- Vanishing on the equations suffices for an algebra map on the quotient. -/
def descend {R : Type u} [CommRing R] [Algebra (MvPolynomial T k) R]
    (v : Z → R) (h : ∀ i, aeval v (relative F i) = 0) : Ring F →ₐ[MvPolynomial T k] R :=
  Ideal.Quotient.liftₐ (relations F) (aeval v) (by
    have e : relations F ≤ RingHom.ker (aeval (R := MvPolynomial T k) v) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact h i
    exact fun _ ha => e ha)

/-- Read off the coordinates of the descended map. -/
theorem descend_apply {R : Type u} [CommRing R] [Algebra (MvPolynomial T k) R]
    (v : Z → R) (h : ∀ i, aeval v (relative F i) = 0) (j : Z) :
    descend F v h (coordinate F j) = v j := aeval_X _ _

/-- The given solution as an actual point of the relative coordinate ring. -/
def scalar (h : Solves F t z) :
    letI := (aeval (R := k) t).toAlgebra
    Ring F →ₐ[MvPolynomial T k] k := by
  letI := (aeval (R := k) t).toAlgebra
  exact descend F z (relative_zero F t z h)

end SHIGURE.Request
