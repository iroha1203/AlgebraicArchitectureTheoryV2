import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedModuleMatrixCompatibility

/-! # Literal overlap products of the original GLs on the common projection -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite PolynomialRealizations
open RealizationFamilies RealizationFamilies.Quotient PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL

variable {X : Scheme.{u}} (R : FppfCover.{u,u} X) {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {n : S.signature.SortType → ℕ} {n' : U.signature.SortType → ℕ}
    {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds U.signature}
    (A : SheafPolynomialModel X S n dA) (B : SheafPolynomialModel X U n' dB)
    (a : Interpretation S U)
    (source : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (n s) ≅
      ((A.pullback (R.f r)).str.carrier s))
    (target : ∀ (r : R.I₀) s, Marked.freeModuleSheaf (R.X r) (n s) ≅
      ((B.pullback (R.f r)).str.carrier (a.onSort s)))
    (G : ∀ r, ChartGL A B a R source target r)

/-- At each original sort the comparisons satisfy the literal ordered
matrix products on its actual geometric double overlaps. -/
def MatrixCompatible : Prop :=
  ∀ s, moduleMatrixCompatible R (A.str.carrier s) (B.str.carrier (a.onSort s))
    (A.carrierRank s).1.quasiCoherent (B.carrierRank (a.onSort s)).1.quasiCoherent
    (fun i => source i s) (fun i => target i s) (fun i => (G i).matrices s)

/-- The ordered products of literal overlap matrices reflect the original module squares. -/
theorem matrixCompatible_iff :
    MatrixCompatible R A B a source target G ↔ Compatible A B a R source target G := by
  unfold MatrixCompatible Compatible PairwiseCompatible
  apply forall_congr'
  intro s
  let M := A.str.carrier s
  let N := B.str.carrier (a.onSort s)
  let hM := (A.carrierRank s).1.quasiCoherent
  let hN := (B.carrierRank (a.onSort s)).1.quasiCoherent
  let raw := moduleMatrixCompatible_iff R M N hM hN
    (fun i => source i s) (fun i => target i s) (fun i => (G i).matrices s)
  let left := (fppfModuleComparison R).obj ⟨M, hM⟩
  let right := (fppfModuleComparison R).obj ⟨N, hN⟩
  have readout :
      (fun i => ((G i).evaluate.onSort s).hom) =
      (fun i => (frameGL (source i s) (target i s) ((G i).matrices s)).hom) :=
    funext (fun i => congrArg Iso.hom ((G i).evaluate_onSort s))
  exact raw.trans (Iff.of_eq (congrArg (PolynomialModuleMarksPairwise R left right) readout.symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
