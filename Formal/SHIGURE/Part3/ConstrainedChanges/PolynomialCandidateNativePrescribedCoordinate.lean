import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedAffineExtraReadout

/-! # Prescribed coordinates restrict along actual affine legs of Theorem 8.6 -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedTestData

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates

/-- The coordinate of a restricted test is the restriction of its prescribed
section along the actual composite map. -/
theorem coordinate_eq_pullback_prescribed {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z] [Algebra k Γ(Y, ⊤)] [Algebra k Γ(Z, ⊤)]
    (D : FramedTestData P Y) (q : Y ⟶ X) (f : Z ⟶ Y)
    (φ : Γ(Y, ⊤) →ₐ[k] Γ(Z, ⊤)) (hφ : φ.toRingHom = f.appTop.hom)
    (i : P.Coordinate) (s : Γ(X, ⊤)) (h : D.readout.coordinates i = q.appTop.hom s) :
    (D.pullback f).readout.coordinates i = (f ≫ q).appTop.hom s := by
  have read := (congrArg (fun x : P.RawData Γ(Z, ⊤) => x.coordinates i) (D.readout_pullback f φ hφ)).trans
    (congrFun (D.readout.mapCoefficients_coordinates φ) i)
  have restricted := congrArg (fun g : Γ(Y, ⊤) →+* Γ(Z, ⊤) => g (q.appTop.hom s)) hφ
  have composite := congrArg (fun g : Γ(X, ⊤) →+* Γ(Z, ⊤) => g s)
    (congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop f q))
  exact read.trans ((congrArg φ h).trans (restricted.trans composite.symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedTestData
