import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedFrameComposition
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapTestCarrierTransition

/-! # Original identity transitions on shared source and target carriers -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates RealizationFamilies
open PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover)

/-- Read the given pairwise basis matrices over overlap sections to test Proposition 7.9 shared
identities. -/
private abbrev originalOverlapMatrices (r l : cover.I₀) (z : P.shape.Vertex) :
    PolynomialBasisFamily Γ(pullback (cover.f r) (cover.f l), ⊤) (P.rank z) := by
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  exact (D.comparison r l).matrices z

/-- The actual identity components of the original geometric overlap GL. -/
abbrev OriginalCarrierOverlapOne (z : P.shape.Vertex) (s : (P.signature z).SortType) : Prop :=
  ∀ r l : cover.I₀, originalOverlapMatrices D r l z s = 1

/-- The original shared-source declaration supplies its overlap identity. -/
theorem originalSharedSourceOverlapOne (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) : D.OriginalCarrierOverlapOne e.1 s := by
  intro r l
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  exact (D.comparison r l).shared_source e s hs

/-- The original shared-target declaration supplies its own overlap identity
at the original interpretation's target sort. -/
theorem originalSharedTargetOverlapOne (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) : D.OriginalCarrierOverlapOne e.2.1 ((P.interpretation e).onSort s) := by
  intro r l
  letI := SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  letI : Algebra k Γ(pullback (cover.f r) (cover.f l), ⊤) :=
    SHIGURE.globalSectionsAlgebra (pairTest T cover r l)
  exact (D.comparison r l).shared_target e s hs

variable (z : P.shape.Vertex) (s : (P.signature z).SortType) (identity : D.OriginalCarrierOverlapOne z s)

include identity in
/-- Use the identity matrix assumption on this sort to reduce the Proposition 7.9 overlap map to a
frame change. -/
private theorem originalCarrierGeometricTransition_of_one (r l : cover.I₀) :
    (D.overlap r l z).hom.onSort s =
      (pullFreeFrame (pullback.fst (cover.f r) (cover.f l)) (D.frame r z s)).inv ≫
      (pullFreeFrame (pullback.snd (cover.f r) (cover.f l)) (D.frame l z s)).hom := by
  let Y := pullback (cover.f r) (cover.f l)
  let K := originalOverlapMatrices D r l z
  have read := D.overlap_onSort r l z s
  have one := basisComponent_hom_one (X := Y) (P.rank z) K s (identity r l)
  change _ = (pullFreeFrame (pullback.fst (cover.f r) (cover.f l)) (D.frame r z s)).inv ≫
    (polynomialBasisSheafAutomorphismMulEquiv Y (P.rank z) K s).hom ≫
    (pullFreeFrame (pullback.snd (cover.f r) (cover.f l)) (D.frame l z s)).hom at read
  rw [one, Category.id_comp] at read
  exact read

include identity in
/-- An original identity component remains the literal frame transition on
all actual tests of the same vertex carrier descent datum. -/
theorem originalCarrierTestTransition_of_one {Y : Scheme.{u}} (q : Y ⟶ T.left)
    {r l : cover.I₀} (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l)
    (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q) :
    ((polynomialCarrierDescentData (P.theory z) (P.rank z) (P.degree z).toSheaf
      cover (D.vertexData z) s).hom q a b ha hb).hom =
        (pullFreeFrame a (D.frame r z s)).inv ≫ (pullFreeFrame b (D.frame l z s)).hom :=
  testFrameTransition_of_geometric
    (pullback.fst (cover.f r) (cover.f l)) (pullback.snd (cover.f r) (cover.f l))
    (pullback.lift a b (ha.trans hb.symm)) a b (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (m := P.rank z s) (A := (D.model r z).str.carrier s) (B := (D.model l z).str.carrier s)
    (D.frame r z s) (D.frame l z s) ((D.overlap r l z).hom.onSort s) _
    (D.testCarrierTransition q a b ha hb z s)
    (D.originalCarrierGeometricTransition_of_one z s identity r l)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
