import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts

/-! # Original shared equations hold on the independent marked charts -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise.RawPairwiseGL PolynomialCandidateComparisonFrames

/-- Pull back a commuting shared frame square at equal ranks to establish the shared chart condition
of Definition 8.5. -/
private theorem pullFreeFrame_square {X Y : Scheme.{u}} (f : Y ⟶ X) {m n : ℕ} {M N : X.Modules}
    (a : Marked.freeModuleSheaf X m ≅ M) (b : Marked.freeModuleSheaf X n ≅ N)
    (same : n = m) (H : M ⟶ N) (square : a.hom ≫ H = (rankFrame same b).hom) :
    (pullFreeFrame f a).hom ≫ (Scheme.Modules.pullback f).map H =
      (rankFrame same (pullFreeFrame f b)).hom := by
  let F := Scheme.Modules.pullback f
  let u := freeModuleSheafPullbackIso f m
  calc
    _ = u.inv ≫ F.map (a.hom ≫ H) := by
      simp only [F, u, pullFreeFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        CategoryTheory.Functor.map_comp, Category.assoc]
    _ = u.inv ≫ F.map (rankFrame same b).hom := congrArg (fun h => u.inv ≫ F.map h) square
    _ = (pullFreeFrame f (rankFrame same b)).hom := rfl
    _ = _ := congrArg Iso.hom (pullFrame_rankFrame f same b)

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (r : A.affineCover.I₀)

/-- Any compatible local frames read the original shared source and
interpreted target equation on every framed affine test. -/
theorem framedSharedGenerator_comm (c : A.FramedAffineChart) (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) :
    (c.frame e.1 s).hom ≫ (A.affinePulledEdge c e).onSort s =
      (rankFrame (P.sharedRanks e s hs) (c.frame e.2.1 ((P.interpretation e).onSort s))).hom := by
  rw [c.frame_shared e.1 s (isOriginalSharedSource P e s hs),
    c.frame_shared e.2.1 ((P.interpretation e).onSort s) (isOriginalSharedTarget P e s hs)]
  exact pullFreeFrame_square c.map
    (A.sharedFrame e.1 s (isOriginalSharedSource P e s hs))
    (A.sharedFrame e.2.1 ((P.interpretation e).onSort s) (isOriginalSharedTarget P e s hs))
    (P.sharedRanks e s hs) ((A.edge e).onSort s) (A.sharedComm e s hs)

/-- The canonical local frames read the original shared source and
interpreted target equation on every selected affine member. -/
theorem affineSharedGenerator_comm (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) :
    (A.affineFrame r e.1 s).hom ≫ (A.affinePulledEdge (A.affineChart r) e).onSort s =
      (rankFrame (P.sharedRanks e s hs) (A.affineFrame r e.2.1 ((P.interpretation e).onSort s))).hom :=
  A.framedSharedGenerator_comm (A.affineChart r) e s hs

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
