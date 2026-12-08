import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterOverlap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapTestCarrierTransition
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalParameterSquareTransfer

/-! # The original parameter square on every prescribed cover test -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open RealizationFamilies PolynomialCandidatePointOverlap

namespace RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (p : P.Parameter)

local notation "w" => P.parameterVertex p
local notation "s" => P.parameterSort p

/-- The raw geometric parameter square gives compatibility on every
prescribed test of the actual generated original vertex descent data. -/
theorem parameterTestSquare {Y : Scheme.{u}} (q : Y ⟶ T.left) {r l : cover.I₀}
    (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l) (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q) :
    (Scheme.Modules.pullback a).map (D.parameter p r) ≫
        ((polynomialCarrierDescentData (P.theory w) (P.rank w) (P.degree w).toSheaf
          cover (D.vertexData w) s).hom q a b ha hb).hom =
      (freeModuleSheafPullbackIso a 1 ≪≫ (freeModuleSheafPullbackIso b 1).symm).hom ≫
        (Scheme.Modules.pullback b).map (D.parameter p l) := by
  let u := pullback.fst (cover.f r) (cover.f l)
  let v := pullback.snd (cover.f r) (cover.f l)
  have geometric : (Scheme.Modules.pullback u).map (D.parameter p r) ≫
      (D.overlap r l w).hom.onSort s =
      (freeModuleSheafPullbackIso u 1 ≪≫ (freeModuleSheafPullbackIso v 1).symm).hom ≫
        (Scheme.Modules.pullback v).map (D.parameter p l) :=
    D.geometricParameterSquare p r l
  rw [D.testCarrierTransition q a b ha hb w s]
  refine freeParameterSquare_along u v (pullback.lift a b (ha.trans hb.symm)) a b
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (D.parameter p r) (D.parameter p l) ((D.overlap r l w).hom.onSort s) _ rfl ?_
  exact geometric

end RawPairwiseGL
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
