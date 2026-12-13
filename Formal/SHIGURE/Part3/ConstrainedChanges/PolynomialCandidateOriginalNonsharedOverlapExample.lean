import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierTransitions
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverCoefficients

/-! # A nonidentity original overlap on a non-shared carrier -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.NonsharedOverlapExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open SheafPolynomialTwoThreeDescentExamples QuadraticCoverExamples RawPairwiseGL

/-- Isolate a single vertex with no edges or relations for a Theorem 8.6 example of a nonshared
carrier. -/
private abbrev shape : FiniteDiagramPresentation where
  Vertex := Unit
  quiver := ⟨fun _ _ => Empty⟩
  vertexFinite := inferInstance
  generatorFinite := inferInstanceAs (Finite (Σ _ : Unit, Σ _ : Unit, Empty))
  RelationName := Empty
  relationFinite := inferInstance
  source i := nomatch i
  target i := nomatch i
  left i := nomatch i
  right i := nomatch i

/-- Discharge generator obligations in the Theorem 8.6 example using the empty edge type at its sole
vertex. -/
private abbrev noEdge (e : shape.Edge) : Empty := e.2.2

/-- Leave the single sort free of operations so a sign change can act in the Theorem 8.6 overlap
example. -/
private abbrev signature : Signature where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity i := nomatch i
  relInputs i := nomatch i
  partialArity i := nomatch i
  quantityArity i := nomatch i

/-- Choose a rank-one sort over the integers with no shared or fixed marks for the Definition 8.5
example. -/
private abbrev spec : PolynomialDiagramSpec ℤ where
  shape := shape
  signature _ := signature
  sortFinite _ := inferInstanceAs (Finite Unit)
  totalFinite _ := inferInstanceAs (Finite Empty)
  quantityFinite _ := inferInstanceAs (Finite Empty)
  relationEmpty _ := inferInstanceAs (IsEmpty Empty)
  partialEmpty _ := inferInstanceAs (IsEmpty Empty)
  LawName _ := Empty
  lawFinite _ := inferInstanceAs (Finite Empty)
  equation _ i := nomatch i
  rank _ _ := 1
  degree _ :=
    { total := fun i => nomatch i
      quantity := fun i => nomatch i }
  interpretation e := nomatch (noEdge e)
  relationTyping i := nomatch i
  sharedSorts _ := ∅
  sharedRanks e _ _ := nomatch (noEdge e)
  FixedBlock := Empty
  fixedBlockFinite := inferInstanceAs (Finite Empty)
  fixedVertex i := nomatch i
  fixedSignature i := nomatch i
  fixedNames i := nomatch i
  fixedRank i := nomatch i
  fixedRanks i := nomatch i
  fixedData i := nomatch i
  InverseName := Empty
  inverseFinite := inferInstanceAs (Finite Empty)
  inverseMark i := nomatch i
  Parameter := Empty
  parameterFinite := inferInstanceAs (Finite Empty)
  parameterVertex i := nomatch i
  parameterSort i := nomatch i
  EquationName := Empty
  equationFinite := inferInstanceAs (Finite Empty)
  UnitName := Empty
  unitFinite := inferInstanceAs (Finite Empty)
  extraEquation i := nomatch i
  unitValue i := nomatch i

/-- Over each integer algebra, use the empty Law and mark families to supply the Theorem 8.6 chart
candidate. -/
private def candidate (R : Type) [CommRing R] [Algebra ℤ R] : CandidateDiagram spec R where
  data :=
    { coefficients := fun _ _ => 0
      matrices := fun e => nomatch (noEdge e)
      parameters := fun i => nomatch i }
  laws _ i := nomatch i
  total e := nomatch (noEdge e)
  quantity e := nomatch (noEdge e)
  shared e := nomatch (noEdge e)
  relations i := nomatch i
  fixed i := nomatch i
  equations i := nomatch i
  unitInverse i := nomatch i
  unitEquation i := nomatch i

/-- View a member of the two-open cover over the integral base for Theorem 8.6 coefficient
evaluation. -/
private abbrev memberTest (r : localCover.I₀) :=
  PolynomialEvaluationChart.coverTest integralTest localCover r

/-- Use the Definition 8.5 candidate over each member's sections to obtain the corresponding chart
point. -/
private abbrev point (r : localCover.I₀) : OriginalCoverPoint spec integralTest localCover r := by
  letI : Algebra ℤ Γ(localCover.X r, ⊤) := SHIGURE.globalSectionsAlgebra (memberTest r)
  exact spec.chartPointCandidateEquiv.symm (candidate Γ(localCover.X r, ⊤))

/-- Select D(2) as the positive frame chart in the Theorem 8.6 sign example. -/
private abbrev two : localCover.I₀ := (0 : Fin 2)
/-- Select D(3) as the negative frame chart in the Theorem 8.6 sign example. -/
private abbrev three : localCover.I₀ := (1 : Fin 2)
/-- Take sections on the actual pairwise pullback as coefficients for the Theorem 8.6 transitions.
-/
private abbrev PairRing (r l : localCover.I₀) : Type := Γ(pullback (localCover.f r) (localCover.f l), ⊤)
/-- Use the single free coordinate to express frame signs in the rank-one group of Definition 8.5.
-/
private abbrev RankOneGL (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 1) R

/-- Choose opposite signs on the two charts over any commutative ring for the Theorem 8.6 descent
test. -/
private def chartFrame (R : Type) [CommRing R] (r : Fin 2) : RankOneGL R :=
  if r = 0 then 1 else -1

/-- Form the target frame times the inverse source frame to test the Theorem 8.6 cocycle on this
cover. -/
private def transition (R : Type) [CommRing R] (r l : Fin 2) :
    PolynomialBasisFamily R (fun _ : Unit => 1) :=
  fun _ => chartFrame R l * (chartFrame R r)⁻¹

/-- Show that ring maps preserve the negative frame used on D(3) in the sign example for Theorem
8.6. -/
private theorem mapGLNegOne {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (-1 : RankOneGL R) = -1 := by
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, Units.val_neg, Units.val_one, Matrix.neg_apply, map_neg,
    Units.val_neg, Units.val_one, Matrix.neg_apply]
  fin_cases i
  fin_cases j
  simp

/-- Use preservation of both signs to restrict the chosen Theorem 8.6 frames along arbitrary ring
maps. -/
private theorem chartFrame_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : Fin 2) :
    Matrix.GeneralLinearGroup.map f (chartFrame R r) = chartFrame S r := by
  by_cases h : r = 0
  · simp only [chartFrame, if_pos h, map_one]
  · simp only [chartFrame, if_neg h, mapGLNegOne]

/-- Transport frame quotients along ring maps to compare all overlap matrices over one ring in
Theorem 8.6. -/
private theorem transition_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r l : Fin 2) :
    PolynomialBasisFamily.mapRing f (transition R r l) = transition S r l := by
  funext s
  change Matrix.GeneralLinearGroup.map f (chartFrame R l * (chartFrame R r)⁻¹) =
    chartFrame S l * (chartFrame S r)⁻¹
  simp only [map_mul, map_inv, chartFrame_map]

/-- Cancel equal frames after restriction to verify the diagonal identity for Theorem 8.6 descent.
-/
private theorem transition_unit {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : Fin 2) :
    PolynomialBasisFamily.mapRing f (transition R r r) = 1 := by
  rw [transition_map]
  funext s
  exact mul_inv_cancel (chartFrame S r)

/-- Cancel the middle frame over the common target ring to verify the Theorem 8.6 triple overlap
law. -/
private theorem transition_cocycle {R S T U : Type}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    (a : R →+* U) (b : S →+* U) (c : T →+* U) (r l t : Fin 2) :
    PolynomialBasisFamily.mapRing a (transition R r t) =
      PolynomialBasisFamily.mapRing b (transition S l t) *
        PolynomialBasisFamily.mapRing c (transition T r l) := by
  simp only [transition_map]
  funext s
  change chartFrame U t * (chartFrame U r)⁻¹ =
    (chartFrame U t * (chartFrame U l)⁻¹) * (chartFrame U l * (chartFrame U r)⁻¹)
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Use the absence of edges, operations and marks to extend signed transitions to Definition 8.5
comparisons. -/
private def signedComparison {R : Type} [CommRing R] [Algebra ℤ R]
    (C E : SemanticDiagram spec R) (r l : Fin 2) : WholeDiagramMatrixComparison C E where
  matrices _ := transition R r l
  shared_source e := nomatch (noEdge e)
  shared_target e := nomatch (noEdge e)
  total_comm _ _ _ _ i := nomatch i
  quantity_comm _ _ _ _ i := nomatch i
  fixed i := nomatch i
  square e := nomatch (noEdge e)
  parameter i := nomatch i

/-- Evaluate the signed comparison over the pullback sections for each pair of charts in the Theorem
8.6 example. -/
private def comparison (r l : localCover.I₀) : OriginalCoverComparison spec integralTest localCover point r l :=
  @signedComparison (PairRing r l) _
    (SHIGURE.globalSectionsAlgebra (pairTest integralTest localCover r l)) _ _ r l

/-- This original coordinate datum has one non-shared rank-one carrier.
Its two chosen frames give actual pairwise GL on the original cover. -/
def originalNonsharedPairwise : RawPairwiseGL spec integralTest localCover where
  point := point
  comparison := comparison
  unit r v :=
    transition_unit
      (pullback.lift (f := localCover.f r) (g := localCover.f r)
        (𝟙 (localCover.X r)) (𝟙 (localCover.X r)) (by simp)).appTop.hom r
  cocycle r l t v :=
    transition_cocycle
      (pairwiseTripleOuter localCover.f r l t).appTop.hom
      (pullback.snd (pullback.snd (localCover.f r) (localCover.f l))
        (pullback.fst (localCover.f l) (localCover.f t))).appTop.hom
      (pullback.fst (pullback.snd (localCover.f r) (localCover.f l))
        (pullback.fst (localCover.f l) (localCover.f t))).appTop.hom r l t

/-- Detect the nonidentity transition in the Theorem 8.6 example by mapping its sole entry through
D(6) to the rationals. -/
private def mixedOverlapRational : PairRing two three →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp
      (pullback.lift overlapToTwo overlapToThree
        (overlapToTwo_triangle.trans overlapToThree_triangle.symm)).appTop.hom)

/-- The original two-chart datum satisfies the unit and cocycle conditions,
and the actual D(6) test detects its nonidentity overlap on the non-shared sort. -/
theorem originalNonsharedOverlap_not_one :
    ¬ originalNonsharedPairwise.OriginalCarrierOverlapOne () () := by
  intro identity
  have mixed := identity two three
  change transition (PairRing two three) two three () = 1 at mixed
  have sign : (-1 : RankOneGL (PairRing two three)) = 1 := by
    simpa only [transition, chartFrame, if_true, if_neg (by decide : (1 : Fin 2) ≠ 0),
      inv_one, mul_one] using mixed
  have read := congrArg (fun A : RankOneGL (PairRing two three) => mixedOverlapRational (A.val 0 0)) sign
  have impossible : (-1 : ℚ) = 1 := by
    simpa only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq, map_neg, map_one]
      using read
  exact (by norm_num : (-1 : ℚ) ≠ 1) impossible

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.NonsharedOverlapExample
