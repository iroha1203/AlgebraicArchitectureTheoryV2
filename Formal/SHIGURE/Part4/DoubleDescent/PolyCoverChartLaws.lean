import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverArithmetic
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafCoverChart

/-! # Testing the recovered polynomial Laws in the given local frames -/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeDescent PolynomialRealizations RealizationFamilies
universe u v
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  {R : Type u} [CommRing R] {J : Type u} (c : R →+* Γ(X, ⊤))
  (L : J → ArithmeticEquation R sig) (D : Data E rank d cover)

/-- The original bounded polynomial model in a given chart. -/
abbrev patch (i : cover.I₀) : SheafPolynomialModel (cover.X i) (equationTheory E) rank d :=
  D.obj i

/-- With frames on affine members, test the model glued from the original
pairs by the residual coefficients in those very frames. No global frame
or equality of frames on an overlap is required. -/
theorem global_iff_coeff_zero [∀ i, IsAffine (cover.X i)]
    (frame : ∀ i s, Marked.freeModuleSheaf (cover.X i) (rank s) ≅
      (patch E rank d cover D i).str.carrier s) :
    arithmeticModelProperty E rank d c L (global E rank d cover D) ↔
      ∀ i j k m, MvPolynomial.coeff m
        (((patch E rank d cover D i).str.toChartNaturalStructure rank ⟨d.total, d.quantity⟩
          (patch E rank d cover D i).bounded (frame i)).arithmeticResidual
            ((cover.f i).appTop.hom.comp c) (L j).2.2 k) = 0 := by
  refine (global_iff E rank d cover c L D).trans ?_
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  let B := patch E rank d cover D i
  exact (B.str.satisfiesLaw_iff_freeChart ((cover.f i).appTop.hom.comp c)
    rank ⟨d.total, d.quantity⟩ B.bounded (frame i) (L j).2.2).trans
      (NaturalStructure.satisfiesLaw_iff_coeff_zero _ _ (L j).2.2)

end SHIGURE.PolyCover
