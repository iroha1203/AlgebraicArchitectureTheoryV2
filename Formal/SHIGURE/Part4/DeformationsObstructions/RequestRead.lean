import Formal.SHIGURE.Part4.DeformationsObstructions.RequestRing

/-! # Reading the internal coordinates in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)

variable {R : Type u} [CommRing R] [Algebra (MvPolynomial T k) R]

/-- Evaluation at the images of the variables is the original map
precomposed with the quotient map. -/
theorem read (g : Ring F →ₐ[MvPolynomial T k] R) :
    aeval (R := MvPolynomial T k) (fun j => g (coordinate F j)) =
      g.comp (Ideal.Quotient.mkₐ _ (relations F)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [aeval_X]
  rfl

/-- The internal coordinates determine the map with fixed demand. -/
theorem ext {f g : Ring F →ₐ[MvPolynomial T k] R}
    (h : ∀ j, f (coordinate F j) = g (coordinate F j)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  rw [← read,← read,funext h]

/-- All the equations vanish on the internal coordinates of a point. -/
theorem read_zero (g : Ring F →ₐ[MvPolynomial T k] R) (i : J) :
    aeval (fun j => g (coordinate F j)) (relative F i) = 0 := by
  have e : relative F i ∈ relations F := Ideal.subset_span (Set.mem_range_self i)
  rw [read,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr e,map_zero]

/-- The given point sends each internal variable to its scalar value. -/
theorem scalar_apply (h : Solves F t z) (j : Z) :
    letI := (aeval (R := k) t).toAlgebra
    scalar F t z h (coordinate F j) = z j := by
  letI := (aeval (R := k) t).toAlgebra
  exact descend_apply F z (relative_zero F t z h) j

end SHIGURE.Request
