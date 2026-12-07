import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonVertex

/-! # Recover the preserving basis after the two affine model readouts -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory PolynomialRealizations SemanticChanges
open PolynomialTotalTerminals PolynomialIndexedEndpointMatrices

variable {R : Type u} [CommRing R] {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    (d : PrimitiveDegreeBounds S.signature) (e : PrimitiveDegreeBounds U.signature)
    (A : SheafPolynomialModel (Spec (.of R)) S m d.toSheaf)
    (B : SheafPolynomialModel (Spec (.of R)) U n e.toSheaf)
    (af : ∀ s, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (m s) ≅ A.str.carrier s)
    (bf : ∀ t, RealizationFamilies.Marked.freeModuleSheaf (Spec (.of R)) (n t) ≅ B.str.carrier t)
    (a : Interpretation S U) (ranks : ∀ s, n (a.onSort s) = m s)
    {A₀ : NaturalModel R S m} {B₀ : NaturalModel R U n}
    (sourceReadout : A.toSpecNaturalModel d af = A₀)
    (targetReadout : B.toSpecNaturalModel e bf = B₀)
    (c : SheafPolynomialEndpointIso a A B)

local notation "affineBasis" => PolynomialCandidateChartEndpoints.basis
  (d := d) (e := e) (A := A) (B := B) (source := af) (target := bf)
  (a := a) (ranks := ranks) (c := c)

local notation "affineMatrices" => PolynomialCandidateChartEndpoints.matrices
  (d := d) (e := e) (A := A) (B := B) (source := af) (target := bf)
  (a := a) (ranks := ranks) (c := c)

/-- Apply the spectrum chart classifier at independent explicit model
indices and transport its primitive proof to the recovered original models. -/
def specVertexBasisAfterReadout :
    ModelBasisComparison A₀ (modelAtRank ((interpretationPullbackFunctor a).obj ⟨n, B₀⟩)
      m (funext ranks)) :=
  reindexModelBasis (R := R) (S := S) (U := U) (m := m) (n := n) a ranks
    (A := A₀) (A' := A.toSpecNaturalModel d af) (B := B₀) (B' := B.toSpecNaturalModel e bf)
    sourceReadout.symm targetReadout.symm affineBasis

/-- The readout transports the model indices and keeps the same full GL
from the two prescribed spectrum frames. -/
theorem specVertexBasisAfterReadout_matrices :
    (specVertexBasisAfterReadout d e A B af bf a ranks sourceReadout targetReadout c).matrices =
      affineMatrices :=
  reindexModelBasis_matrices (R := R) (S := S) (U := U) (m := m) (n := n) a ranks
    (A := A₀) (A' := A.toSpecNaturalModel d af) (B := B₀) (B' := B.toSpecNaturalModel e bf)
    sourceReadout.symm targetReadout.symm affineBasis

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
