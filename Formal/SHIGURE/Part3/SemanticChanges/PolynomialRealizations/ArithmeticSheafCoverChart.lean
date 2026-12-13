import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticResidual
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafFreeChart
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafPullback

/-! # Residual coefficients on an fppf cover by free affine charts

The original model supplies the degree bounds and locally free carriers.
The chosen frames belong to the pullback models on the members of the cover.
Each residual is computed in the member's own section ring.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

/-- Proposition 7.9(3) for a Definition 6.1 Law. Vanishing of every coefficient
in every chosen local frame is equivalent to equality on all original scheme tests. -/
theorem SheafPolynomialModel.satisfiesLaw_iff_cover_coeff_zero
    {k : Type u} [CommRing k] {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (A : SheafPolynomialModel X T rank d) (c : k →+* Γ(X, ⊤))
    (cover : FppfCover.{u,v} X) [∀ i, IsAffine (cover.X i)]
    (frame : ∀ i s, RealizationFamilies.Marked.freeModuleSheaf (cover.X i) (rank s) ≅
      (A.pullback (cover.f i)).str.carrier s)
    {Δ : List T.signature.SortType} {s : T.signature.SortType} (L : PolynomialLaw k T.signature Δ s) :
    A.str.SatisfiesLaw c L ↔ ∀ i j m, MvPolynomial.coeff m
      (((A.pullback (cover.f i)).str.toChartNaturalStructure rank ⟨d.total, d.quantity⟩
        (A.pullback (cover.f i)).bounded (frame i)).arithmeticResidual
          ((cover.f i).appTop.hom.comp c) L j) = 0 := by
  rw [A.str.satisfiesLaw_iff_cover c cover L (A.carrierRank s).1.quasiCoherent]
  apply forall_congr'
  intro i
  let B := A.pullback (cover.f i)
  exact (B.str.satisfiesLaw_iff_freeChart ((cover.f i).appTop.hom.comp c)
    rank ⟨d.total, d.quantity⟩ B.bounded (frame i) L).trans
      (NaturalStructure.satisfiesLaw_iff_coeff_zero _ _ L)

end SHIGURE.PolynomialRealizations
