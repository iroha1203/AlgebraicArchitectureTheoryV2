import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafFreeChart
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFreeChartModels

/-! # Arithmetic Laws in the actual spectrum coordinates of Theorem 8.6

The affine chart in Proposition 7.9 has coefficients in global sections.
The diagram records elements of the original test ring. The canonical
ring isomorphism detects vanishing of every residual coefficient.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory RealizationFamilies

variable {k R : Type u} [CommRing k] [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ} (d : PrimitiveDegreeBounds T.signature)
  (A : SheafPolynomialModel (Spec (.of R)) T rank d.toSheaf)
  (frame : ∀ s, Marked.freeModuleSheaf (Spec (.of R)) (rank s) ≅ A.str.carrier s)

/-- The scalar map of the test is normalized together with the operations.
This equivalence concerns the independent model, before testing the extras. -/
theorem SheafPolynomialModel.satisfiesLaw_iff_specChart (c : k →+* Γ(Spec (.of R), ⊤))
    {Δ : List T.signature.SortType} {s : T.signature.SortType}
    (L : PolynomialLaw k T.signature Δ s) :
    A.str.SatisfiesLaw c L ↔
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := T) (rank := rank) d A frame).val.satisfiesLaw
        ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toRingHom.comp c) L := by
  rw [A.str.satisfiesLaw_iff_freeChart c rank d A.bounded frame L,
    SheafPolynomialModel.toSpecNaturalModel_val,
    NaturalStructure.satisfiesLaw_iff_coeff_zero, NaturalStructure.satisfiesLaw_iff_coeff_zero]
  refine forall_congr' fun j => forall_congr' fun m => ?_
  rw [NaturalStructure.arithmeticResidual_coeff_baseChange]
  exact ((Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.map_eq_zero_iff).symm

end SHIGURE.PolynomialRealizations
