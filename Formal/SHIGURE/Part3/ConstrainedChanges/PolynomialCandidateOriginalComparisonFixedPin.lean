import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedMarkDescent

/-! # The fixed-mark module pin used by an actual comparison -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)

attribute [local instance] fixedRelEmpty fixedPartialEmpty

/-- The original fixed pin contains every vector of the prescribed fixed
source via its actual fixed frame and descended mark. -/
def originalFixedComparisonPin :
    Marked.freeModuleSheaf T.left (P.fixedRank b s) ⟶
      (D.globalModel (P.fixedVertex b)).str.carrier ((P.fixedNames b).val.onSort s) :=
  (originalFixedFrame (P := P) (T := T) b s).hom ≫ ((D.originalDescendedFixedMark b).onSort s).hom

/-- The fixed pin restricts through the same actual vertex counit to the
original chart's fixed mark on all original vectors. -/
theorem originalFixedComparisonPin_recovers (r : cover.I₀) :
    (freeModuleSheafPullbackIso (cover.f r) (P.fixedRank b s)).inv ≫
      (Scheme.Modules.pullback (cover.f r)).map (D.originalFixedComparisonPin b s) ≫
      (polynomialDescendedLocalCarrierIso (P.equation (P.fixedVertex b)) (P.rank (P.fixedVertex b))
        (P.degree (P.fixedVertex b)).toSheaf cover (D.vertexData (P.fixedVertex b)) r
        ((P.fixedNames b).val.onSort s)).hom =
    (pullFreeFrame (cover.f r) (originalFixedFrame (P := P) (T := T) b s)).hom ≫ ((D.fixedMark b r).onSort s).hom := by
  let F := Scheme.Modules.pullback (cover.f r)
  let α := originalFixedFrame (P := P) (T := T) b s
  let m := ((D.originalDescendedFixedMark b).onSort s).hom
  let ε := polynomialDescendedLocalCarrierIso (P.equation (P.fixedVertex b)) (P.rank (P.fixedVertex b))
    (P.degree (P.fixedVertex b)).toSheaf cover (D.vertexData (P.fixedVertex b)) r
    ((P.fixedNames b).val.onSort s)
  let f := (freeModuleSheafPullbackIso (cover.f r) (P.fixedRank b s)).inv
  have read : F.map m ≫ ε.hom = ((D.fixedMark b r).onSort s).hom :=
    congrArg Iso.hom (D.originalDescendedFixedMark_recovers b r s)
  change f ≫ F.map (α.hom ≫ m) ≫ ε.hom =
    (f ≫ F.map α.hom) ≫ ((D.fixedMark b r).onSort s).hom
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun g => f ≫ F.map α.hom ≫ g) read

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
