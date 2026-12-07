import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedGeometricTransition
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapTestCarrierTransition

/-! # Identity components of actual original overlap transitions on tests -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (f : P.FixedBlock)

local notation "w" => P.fixedVertex f

/-- On the original fixed sorts, the generated arbitrary-test transition
is the identity in the actual pulled vertex frames. -/
theorem fixedTestCarrierTransition {Y : Scheme.{u}} (q : Y ⟶ T.left)
    {r l : cover.I₀} (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l)
    (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q) (s : (P.fixedSignature f).SortType) :
    let t := (P.fixedNames f).val.onSort s
    ((polynomialCarrierDescentData (P.theory w) (P.rank w) (P.degree w).toSheaf
      cover (D.vertexData w) t).hom q a b ha hb).hom =
        (pullFreeFrame a (D.frame r w t)).inv ≫ (pullFreeFrame b (D.frame l w t)).hom := by
  let t := (P.fixedNames f).val.onSort s
  refine testFrameTransition_of_geometric
    (pullback.fst (cover.f r) (cover.f l)) (pullback.snd (cover.f r) (cover.f l))
    (pullback.lift a b (ha.trans hb.symm)) a b (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (m := P.rank w t) (A := (D.model r w).str.carrier t) (B := (D.model l w).str.carrier t)
    (D.frame r w t) (D.frame l w t) ((D.overlap r l w).hom.onSort t) _ ?_ ?_
  · exact D.testCarrierTransition q a b ha hb w t
  · exact D.fixedGeometricCarrierTransition f r l s

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
