import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentTwoThreeFixedCounit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentTwoThreeFixedMatrixReadout

/-! # A different original fixed matrix on D(3) is a failed effectivity input -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL RealizationFamilies
open SheafPolynomialTwoThreeDescentExamples

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- Keep the positive name's interpretation fixed while changing its matrix in the Definition 8.5
overlap test. -/
private abbrev a := (spec.fixedNames .positive).val.toInterpretation (T := spec.theory (spec.fixedVertex .positive))
/-- Use the positive block's integral source for both local endpoint families in the descent test of
Proposition 7.9. -/
private noncomputable abbrev F := originalFixedSource spec integral .positive
/-- Keep the original target vertex model on both opens to isolate the changed identification in
Definition 8.5. -/
private noncomputable abbrev M := diagram.model (spec.fixedVertex .positive)

/-- Decode the negative matrix under the positive name on D(3) to test failure of overlap
compatibility in Proposition 7.9. -/
private noncomputable def wrongAtThree :
    SheafPolynomialEndpointIso a (F.pullback (localMap 1)) (M.pullback (localMap 1)) :=
  (diagram.affineFixedIdentificationEquiv three .positive).symm
    (diagram.affineFixedIdentificationMatrices three .negative)

/-- Replace only the second actual chart by the other preserving matrix
on the same named proper reduct and the same ambient model. -/
noncomputable def wrongTwoThreeFixed (r : Fin 2) :
    SheafPolynomialEndpointIso a (F.pullback (localMap r)) (M.pullback (localMap r)) :=
  Function.update (twoThreeFixedLocal .positive) 1 wrongAtThree r

/-- Use the distinct chart indices to keep the D(2) restriction unchanged in the fixed-mark descent
test of Proposition 7.9. -/
private theorem agreesOnTwo :
    twoThreeFixedLocal .positive (0 : Fin 2) = wrongTwoThreeFixed (0 : Fin 2) :=
  (Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) wrongAtThree (twoThreeFixedLocal .positive)).symm

/-- Recover the negative identification from the substituted D(3) matrix to contradict agreement on
the overlap in Proposition 7.9. -/
private theorem wrongAtThree_recovers :
    wrongTwoThreeFixed (1 : Fin 2) = diagram.affineFixedMark three .negative := by
  have selected : wrongTwoThreeFixed (1 : Fin 2) = wrongAtThree := by
    unfold wrongTwoThreeFixed
    exact Function.update_self (1 : Fin 2) wrongAtThree (twoThreeFixedLocal .positive)
  have decoded : wrongAtThree = diagram.affineFixedMark three .negative := by
    unfold wrongAtThree
    exact diagram.affineFixedIdentification_recovers three .negative
  exact selected.trans decoded

/-- Swapping the literal D(3) matrix to the other proper fixed name makes
this actual two-member family fail the exact native effectivity premise. -/
theorem wrongTwoThreeFixed_not_compatible : ¬ EndpointNativeCoverCompatible localCover wrongTwoThreeFixed := by
  intro compatible
  let l := diagram.chartOverlapLeft two three
  let r := diagram.chartOverlapRight two three
  let q := diagram.chartOverlapBase two three
  let left : _ ⟶ localCover.X (0 : Fin 2) := l.hom
  let right : _ ⟶ localCover.X (1 : Fin 2) := r.hom
  let s : (spec.fixedSignature .positive).SortType := ()
  have hl : left ≫ localCover.f (0 : Fin 2) = q := l.over
  have hr : right ≫ localCover.f (1 : Fin 2) = q := r.over
  have sameLocal :
      (Scheme.Modules.pullback right).map ((twoThreeFixedLocal .positive (1 : Fin 2)).onSort s).hom =
        (Scheme.Modules.pullback right).map ((wrongTwoThreeFixed (1 : Fin 2)).onSort s).hom :=
    endpointCompatible_cancelSource (A := F) (B := M) (a := a)
      localCover (twoThreeFixedLocal .positive) wrongTwoThreeFixed (twoThreeFixedDatum .positive).property
      compatible s q (i := (0 : Fin 2)) (j := (1 : Fin 2)) left right hl hr agreesOnTwo
  have original : twoThreeFixedLocal .positive (1 : Fin 2) = diagram.affineFixedMark three .positive :=
    diagram.affineFixedIdentification_recovers three .positive
  let read (c : SheafPolynomialEndpointIso a (F.pullback (localMap 1)) (M.pullback (localMap 1))) :=
    (Scheme.Modules.pullback right).map (c.onSort s).hom
  have sameRight := (congrArg read original).symm.trans (sameLocal.trans (congrArg read wrongAtThree_recovers))
  have equal := rightMatrix_eq_of_overlapIso_eq (Iso.ext sameRight)
  exact namedFixed_geometric_overlap_wrong_mark ((namedFixed_geometric_overlap .positive).1.trans equal)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
