import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCommonShape

/-! # All whole comparisons between objects presented on different covers -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateCommonRefinement

section ReflectGenerator

variable {X : Scheme.{u}} (R : FppfCover.{u,u} X) {S U S' U' : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
    [IsEmpty U'.signature.Rel] [IsEmpty U'.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    {m' : S'.signature.SortType → ℕ} {n' : U'.signature.SortType → ℕ}
    {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds U.signature}
    {dA' : SheafPolynomialDegreeBounds S'.signature} {dB' : SheafPolynomialDegreeBounds U'.signature}
    {A : SheafPolynomialModel X S m dA} {B : SheafPolynomialModel X U n dB}
    {A' : SheafPolynomialModel X S' m' dA'} {B' : SheafPolynomialModel X U' n' dB'}
    {a : Interpretation S S'} {b : Interpretation U U'} {i : Interpretation S U}
    {j : Interpretation S' U'}
    (α : S ≅ S') (β : U ≅ U')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange j A' B')
    (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
    (c : SheafPolynomialEndpointIso a A A') (d : SheafPolynomialEndpointIso b B B')

/-- The original raw generator square holds precisely when it holds after
pullback to every member of the actual common cover. -/
theorem originalGeneratorSquare_iff_pullback :
    SheafPolynomialRawComparisonSquare α β ha hb H K q (c, d) ↔
      ∀ r : R.I₀, SheafPolynomialRawComparisonSquare α β ha hb (H.pullback (R.f r))
        (K.pullback (R.f r)) q (c.pullback (R.f r), d.pullback (R.f r)) := by
  constructor
  · intro h r
    exact ((SheafPolynomialChangeComparison.ofRawSquare (c, d) h).pullback (R.f r)).rawSquare
  · intro h s
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf R
      (A.carrierRank s).1.quasiCoherent (B'.carrierRank (b.onSort (i.onSort s))).1.quasiCoherent
    intro r
    simpa only [Functor.map_comp, eqToHom_map, SheafPolynomialEndpointIso.pullback_onSort,
      Functor.mapIso_hom, SheafPolynomialChange.pullback_onSort] using h r s

end ReflectGenerator

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL P T C) (F : RawPairwiseGL Q T E)
    (shape : P.shape = Q.shape)

/-- Match vertices and generators by shape equality before gluing the Theorem 8.6 comparison on two
covers. -/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)
    (q : ∀ e : P.shape.Edge, Theory.ofInterpretation (P.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (Q.interpretation (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)))
    (ranks : ∀ z s, Q.rank ((comparisonQuiver shape).obj z) ((a z).onSort s) = P.rank z s)

open PolynomialCandidateComparisonFrames PolynomialCandidateRefinedEndpointGL

local notation "R" => PolynomialCandidateCommonRefinement.cover C E
local notation "lawD" => D.originalPointLocalLaws
local notation "lawF" => F.originalPointLocalLaws

/-- Read the original source chart frame through its own leg to the actual common refinement. -/
abbrev refinedSourceFrame (z : P.shape.Vertex) (r : (R).I₀) (s : (P.signature z).SortType) :=
  D.projectedFrame (left C E) r z s

/-- Read the original target chart frame through its own leg and transport its prescribed rank. -/
abbrev refinedTargetFrame (z : P.shape.Vertex) (r : (R).I₀) (s : (P.signature z).SortType) :=
  rankFrame (ranks z s) (F.projectedFrame (right C E) r ((comparisonQuiver shape).obj z) ((a z).onSort s))

/-- A vertex comparison consists of the full GL on every selected member of
the literal common refinement, compatible on its actual double overlaps. -/
abbrev RefinedVertexGL (z : P.shape.Vertex) :=
  {G : ∀ r, ChartGL (D.globalModel z) (F.globalModel ((comparisonQuiver shape).obj z)) (a z) R
      (refinedSourceFrame (E := E) D z) (refinedTargetFrame (C := C) F shape a ranks z) r //
    Compatible (D.globalModel z) (F.globalModel ((comparisonQuiver shape).obj z)) (a z) R
      (refinedSourceFrame (E := E) D z) (refinedTargetFrame (C := C) F shape a ranks z) G}

/-- Use matched ranks and projected frames to recover a Theorem 8.6 vertex isomorphism from
compatible charts. -/
private abbrev refinedVertexEquiv (z : P.shape.Vertex) :=
  endpointEquiv (D.globalModel z) (F.globalModel ((comparisonQuiver shape).obj z)) (a z) R
    (refinedSourceFrame (E := E) D z) (refinedTargetFrame (C := C) F shape a ranks z)

/-- Descend each source edge using its chart laws before testing the Theorem 8.6 generator square
locally. -/
private abbrev originalSourceChange (e : P.shape.Edge) := D.localDiagram.descendedChange lawD e

/-- Use shape equality and the target chart laws to descend the matching edge in the Theorem 8.6
square. -/
private abbrev originalTargetChange (e : P.shape.Edge) :=
  F.localDiagram.descendedChange lawF (PolynomialCandidateGlobalHom.targetEdge (comparisonQuiver shape) e)

/-- A comparison contains the compatible full GL families at all original
vertices and the local naturality square at every original generator. -/
abbrev RefinedWholeGL :=
  {G : ∀ z, RefinedVertexGL D F shape a ranks z //
    ∀ (e : P.shape.Edge) (r : (R).I₀),
      SheafPolynomialRawComparisonSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
        ((originalSourceChange D e).pullback ((R).f r))
        ((originalTargetChange F shape e).pullback ((R).f r)) (q e)
          (((G e.1).val r).evaluate, ((G e.2.1).val r).evaluate)}

/-- Use fppf descent to glue rank-matched vertex comparisons and reflect the generator squares for
Theorem 8.6. -/
private def refinedRawHomEquiv :
    RefinedWholeGL D F shape a α ha q ranks ≃
      PolynomialCandidateGlobalHom.Raw D.localDiagram F.localDiagram (comparisonQuiver shape)
        lawD lawF a α ha q := by
  refine Equiv.subtypeEquiv (Equiv.piCongrRight (refinedVertexEquiv D F shape a ranks)) ?_
  intro G
  apply forall_congr'
  intro e
  refine Iff.trans ?_ (originalGeneratorSquare_iff_pullback R _ _ _ _ _ _ _ _ _).symm
  apply forall_congr'
  intro r
  have h₁ := endpointEquiv_recovers (D.globalModel e.1) (F.globalModel ((comparisonQuiver shape).obj e.1))
    (a e.1) R (refinedSourceFrame (E := E) D e.1) (refinedTargetFrame (C := C) F shape a ranks e.1) (G e.1) r
  have h₂ := endpointEquiv_recovers (D.globalModel e.2.1) (F.globalModel ((comparisonQuiver shape).obj e.2.1))
    (a e.2.1) R (refinedSourceFrame (E := E) D e.2.1) (refinedTargetFrame (C := C) F shape a ranks e.2.1) (G e.2.1) r
  change _ ↔ SheafPolynomialRawComparisonSquare (α e.1) (α e.2.1) (ha e.1) (ha e.2.1)
    ((originalSourceChange D e).pullback ((R).f r)) ((originalTargetChange F shape e).pullback ((R).f r))
    (q e) (((refinedVertexEquiv D F shape a ranks e.1) (G e.1)).pullback ((R).f r),
      ((refinedVertexEquiv D F shape a ranks e.2.1) (G e.2.1)).pullback ((R).f r))
  rw [h₁, h₂]

/-- The all-Hom equivalence for two original diagram candidates, each on
its own fppf cover. The candidate Hom consists of actual full matrices
on their common refinement, and reassembly keeps the whole original path
quotient and both original global objects. -/
def refinedWholeHomEquiv :
    RefinedWholeGL D F shape a α ha q ranks ≃
      PolynomialCandidateGlobalHom.Whole D.localDiagram F.localDiagram (comparisonQuiver shape)
        lawD lawF (polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram lawF) α :=
  (refinedRawHomEquiv D F shape a α ha q ranks).trans
    (PolynomialCandidateGlobalHom.homEquiv D.localDiagram F.localDiagram (comparisonQuiver shape)
      lawD lawF (polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram lawF) a α ha q)

/-- Evaluation and restriction recover the original vertex comparison on
the selected common chart, including its inverse. -/
theorem refinedWholeHomEquiv_vertex_restrict
    (G : RefinedWholeGL D F shape a α ha q ranks) (z : P.shape.Vertex) (r : (R).I₀) :
    (PolynomialCandidateGlobalHom.readEndpoint D.localDiagram F.localDiagram (comparisonQuiver shape)
      lawD lawF (polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram lawF)
      a α ha ((refinedWholeHomEquiv D F shape a α ha q ranks) G) z).pullback ((R).f r) =
      ((G.val z).val r).evaluate := by
  let hTarget := polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram lawF
  let assemble := PolynomialCandidateGlobalHom.homEquiv D.localDiagram F.localDiagram
    (comparisonQuiver shape) lawD lawF hTarget a α ha q
  let raw := (refinedRawHomEquiv D F shape a α ha q ranks) G
  have back := congrArg
    (fun b : PolynomialCandidateGlobalHom.Raw D.localDiagram F.localDiagram (comparisonQuiver shape)
        lawD lawF a α ha q => b.val z) (assemble.left_inv raw)
  change PolynomialCandidateGlobalHom.readEndpoint D.localDiagram F.localDiagram (comparisonQuiver shape)
    lawD lawF hTarget a α ha ((refinedWholeHomEquiv D F shape a α ha q ranks) G) z =
      (refinedVertexEquiv D F shape a ranks z) (G.val z) at back
  rw [back]
  exact endpointEquiv_recovers (D.globalModel z) (F.globalModel ((comparisonQuiver shape).obj z))
    (a z) R (refinedSourceFrame (E := E) D z) (refinedTargetFrame (C := C) F shape a ranks z) (G.val z) r

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
