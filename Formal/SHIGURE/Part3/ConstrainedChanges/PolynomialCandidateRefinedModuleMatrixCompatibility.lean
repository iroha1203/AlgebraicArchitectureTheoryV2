import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleMarksMatrixOverlap

/-! # Geometric matrix products for two arbitrary original framed module descents -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite PolynomialRealizations
open RealizationFamilies RealizationFamilies.Quotient PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL

variable {X : Scheme.{u}} (R : FppfCover.{u,u} X)
    (M N : X.Modules) (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    {m : ℕ}
    (source : ∀ r : R.I₀, Marked.freeModuleSheaf (R.X r) m ≅ (Scheme.Modules.pullback (R.f r)).obj M)
    (target : ∀ r : R.I₀, Marked.freeModuleSheaf (R.X r) m ≅ (Scheme.Modules.pullback (R.f r)).obj N)
    (G : ∀ r : R.I₀, Matrix.GeneralLinearGroup (Fin m) Γ(R.X r, ⊤))

private abbrev p (r l : R.I₀) := pullback.fst (R.f r) (R.f l)
private abbrev t (r l : R.I₀) := pullback.snd (R.f r) (R.f l)

private abbrev datum (M : X.Modules) (hM : IsQuasiCoherentModule M) :=
  (fppfModuleComparison R).obj ⟨M, hM⟩

private abbrev evaluated (r : R.I₀) := (frameGL (source r) (target r) (G r)).hom

/-- The literal matrix product equation in the four original pulled frames.
Each compared arrow is exactly the evaluation of its supplied full GL. -/
def moduleMatrixCompatible : Prop :=
  PolynomialModuleMarksMatrixPairwise R (datum R M hM) (datum R N hN) (evaluated R M N source target G)
    (fun r l => pullFreeFrame (p R r l) (source r)) (fun r l => pullFreeFrame (t R r l) (source l))
    (fun r l => pullFreeFrame (p R r l) (target r)) (fun r l => pullFreeFrame (t R r l) (target l))

/-- The established injectivity of the actual framed matrix equivalence
reflects precisely the original pairwise native square. -/
theorem moduleMatrixCompatible_iff :
    moduleMatrixCompatible R M N hM hN source target G ↔
      PolynomialModuleMarksPairwise R (datum R M hM) (datum R N hN) (evaluated R M N source target G) :=
  polynomialModuleMarksMatrixPairwise_iff R (datum R M hM) (datum R N hN) (evaluated R M N source target G)
    (fun r l => pullFreeFrame (p R r l) (source r)) (fun r l => pullFreeFrame (t R r l) (source l))
    (fun r l => pullFreeFrame (p R r l) (target r)) (fun r l => pullFreeFrame (t R r l) (target l))

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
