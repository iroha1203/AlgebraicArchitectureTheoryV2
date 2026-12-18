import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawRing

/-! # The quotient by the extra Law in Proposition 12.23

## Implementation notes

Taking the quotient of the original chart by the class of `y` keeps the
projection from that chart explicit. A presentation by the simultaneous
relations `xy = 0` and `y = 0` would require a separate comparison with
this projection. The inverse evaluates polynomials at the surviving class of `x`.
-/

noncomputable section
namespace SHIGURE.AxisLaw
universe u
open scoped Polynomial
variable (k : Type u) [Field k]

/-- The new chart of Proposition 12.23 over its arbitrary ground field
is the affine line obtained by imposing the second coordinate law. -/
def quotientEquiv : (Plane k ⧸ Ideal.span {coordinate k 1}) ≃ₐ[k] k[X] := by
  let I : Ideal (Plane k) := Ideal.span {coordinate k 1}
  let q := Ideal.Quotient.mkₐ k I
  have h : I ≤ RingHom.ker (impose k) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (second k)
  let f := Ideal.Quotient.liftₐ I (impose k) (fun _ ha => h ha)
  let g : k[X] →ₐ[k] (Plane k ⧸ I) := Polynomial.aeval (q (coordinate k 0))
  have gx : g Polynomial.X = q (coordinate k 0) := Polynomial.aeval_X _
  have qy : q (coordinate k 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Polynomial.algHom_ext
    exact (congrArg f gx).trans (first k)
  · apply Ideal.Quotient.algHom_ext k
    apply ext
    intro i
    change g (impose k (coordinate k i)) = q (coordinate k i)
    fin_cases i
    · exact (congrArg g (first k)).trans gx
    · exact (congrArg g (second k)).trans ((map_zero g).trans qy.symm)

/-- Over the field of Proposition 12.23, `quotientEquiv` identifies the
quotient projection with the substitution used to compare lifts. -/
theorem quotientEquiv_comp_mkₐ :
    (quotientEquiv k).toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {coordinate k 1})) =
      impose k :=
  AlgHom.ext fun _ => rfl

end SHIGURE.AxisLaw
