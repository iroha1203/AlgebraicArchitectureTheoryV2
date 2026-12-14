import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonGeneratorSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData

/-! # A rank-one original chart on the actual D(2), D(3) cover

The zero retained vectors are preserved by either GL sign. The actual
generator is the rank-one identity between two distinct vertices. Changing
only the target sign on D(2) violates both comparison conditions.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.OriginalComparisonCoverExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedEndpointMatrices MvPolynomial
open SheafPolynomialTwoThreeDescentExamples QuadraticCoverExamples
open RawPairwiseGL PolynomialCandidateComparisonFrames

/-- A single sort without primitive symbols lets either rank-one sign preserve the vertex data of
Definition 8.5. -/
private abbrev signature : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity e := nomatch e
  relInputs e := nomatch e
  partialArity e := nomatch e
  quantityArity e := nomatch e

/-- Use one arrow from false to true to test independent choices of endpoint signs in Definition
8.5. -/
private abbrev Generator (a b : Bool) := { _unit : Unit // a = false ∧ b = true }

/-- Use two vertices and no path relations to isolate the generator equation in the example for
Theorem 8.6. -/
private def shape : FiniteDiagramPresentation.{0} where
  Vertex := Bool
  quiver := ⟨Generator⟩
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ a : Bool, Σ b : Bool, Generator a b)
    infer_instance
  RelationName := PEmpty
  relationFinite := inferInstance
  source r := nomatch r
  target r := nomatch r
  left r := nomatch r
  right r := nomatch r

/-- The original two-vertex specification used in the comparison examples. -/
abbrev spec : PolynomialDiagramSpec ℤ where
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
  interpretation _ := Interpretation.identity
    (equationTheory (sig := signature) (fun i : Empty => nomatch i))
  relationTyping i := nomatch i
  sharedSorts _ := ∅
  sharedRanks _ _ h := False.elim (Set.notMem_empty _ h)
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
  Parameter := Bool
  parameterFinite := inferInstanceAs (Finite Bool)
  parameterVertex _ := false
  parameterSort _ := ()
  EquationName := Unit
  equationFinite := inferInstanceAs (Finite Unit)
  UnitName := Unit
  unitFinite := inferInstanceAs (Finite Unit)
  extraEquation _ := X (.inr (.inr ⟨false, 0⟩)) - X (.inr (.inr ⟨true, 0⟩))
  unitValue _ := 1

/-- The original rank-one generator from the first vertex to the second. -/
abbrev edge : spec.shape.Edge := ⟨false, true, ⟨(), rfl, rfl⟩⟩
/-- Chart index for Theorem 8.6. Inverting two selects the first rank-one chart for comparing signs
on the overlap with D(3). -/
abbrev two : localCover.I₀ := (0 : Fin 2)
/-- Choose D(3) as the second chart for testing the two signs on the overlap in Theorem 8.6. -/
private abbrev three : localCover.I₀ := (1 : Fin 2)
/-- Restrict the integral test to a cover member for evaluation of the rank-one candidate in Theorem
8.6. -/
private abbrev chartTest (r : localCover.I₀) := PolynomialEvaluationChart.coverTest integralTest localCover r
/-- The chart section ring supplies coefficients for the local signs in the descent example of
Theorem 8.6. -/
private abbrev R (r : localCover.I₀) : Type := Γ(localCover.X r, ⊤)
/-- Use sections on the double pullback to compare both restricted signs as required by Proposition
7.9. -/
private abbrev S (r l : localCover.I₀) : Type := Γ(pullback (localCover.f r) (localCover.f l), ⊤)

/-- Use the identity matrix and two zero vectors over the integers to test comparisons in Definition
8.5. -/
private def originalData : spec.RawData ℤ where
  coefficients _ i := by
    rcases i with ⟨i, _, _⟩ | ⟨i, _, _⟩
    all_goals exact nomatch i
  matrices _ _ := 1
  parameters _ _ := 0

/-- Select the sole entry of either retained vector for the extra equation of Definition 8.5. -/
private abbrev parameterCoordinate (b : Bool) : spec.Coordinate :=
  .inr (.inr ⟨b, 0⟩)

/-- Read the chosen zero vector at its only entry to evaluate the parameter variable in Definition
8.5. -/
private theorem parameterValue (b : Bool) : originalData.coordinates (parameterCoordinate b) = (0 : ℤ) := rfl

/-- Represent either retained entry by a coordinate variable for the difference equation of
Definition 8.5. -/
private def parameterPolynomial (b : Bool) : MvPolynomial spec.Coordinate ℤ :=
  X (parameterCoordinate b)

/-- Use evaluation of a variable at the integral data to compute each term of the extra equation in
Definition 8.5. -/
private theorem parameterEval (b : Bool) :
    MvPolynomial.aeval (R := ℤ) originalData.coordinates (parameterPolynomial b) = (0 : ℤ) :=
  (MvPolynomial.aeval_X (R := ℤ) originalData.coordinates (parameterCoordinate b)).trans (parameterValue b)

/-- Subtract the two zero parameter values to certify the integral candidate's extra equation in
Definition 8.5. -/
private theorem equationEval (i : spec.EquationName) :
    aeval originalData.coordinates (spec.extraEquation i) = 0 :=
  (map_sub (MvPolynomial.aeval (R := ℤ) originalData.coordinates)
    (parameterPolynomial false) (parameterPolynomial true)).trans
    ((congrArg₂ (fun a b : ℤ => a - b) (parameterEval false) (parameterEval true)).trans (sub_self 0))

/-- Use one as its own inverse to supply the unit equation of Definition 8.5 for the constant
polynomial. -/
private theorem unitEval (i : spec.UnitName) :
    (1 : ℤ) * aeval originalData.coordinates (spec.unitValue i) = 1 := by
  change (1 : ℤ) * MvPolynomial.aeval (R := ℤ) originalData.coordinates 1 = 1
  rw [map_one, one_mul]

/-- The integral equations suffice for the candidate of Theorem 8.6 since primitives and relations
are absent. -/
private def originalCandidate : CandidateDiagram spec ℤ where
  data := originalData
  laws _ i := Empty.elim i
  total _ i := Empty.elim i
  quantity _ i := Empty.elim i
  shared _ _ h := False.elim (Set.notMem_empty _ h)
  relations i := PEmpty.elim i
  fixed i := Empty.elim i
  equations := equationEval
  unitInverse _ := 1
  unitEquation := unitEval

/-- Convert the integral candidate after base change to a chart point for the cover example of
Theorem 8.6. -/
private def point (r : localCover.I₀) : OriginalCoverPoint spec integralTest localCover r := by
  letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
  exact spec.chartPointCandidateEquiv.symm (originalCandidate.mapCoefficients (Algebra.ofId ℤ (R r)))

/-- Cancel the chart equivalence to read local matrices and restrictions from the integral data in
Theorem 8.6. -/
private theorem point_read (r : localCover.I₀) :
    letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
    spec.chartPointCandidateEquiv (point r) = originalCandidate.mapCoefficients (Algebra.ofId ℤ (R r)) := by
  letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
  exact spec.chartPointCandidateEquiv.apply_symm_apply _

/-- Use compatibility of integer algebra maps to identify iterated restrictions of the candidate in
Theorem 8.6. -/
private theorem constantRestriction {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →ₐ[ℤ] B) :
    (originalCandidate.mapCoefficients (Algebra.ofId ℤ A)).mapCoefficients f =
      originalCandidate.mapCoefficients (Algebra.ofId ℤ B) :=
  (originalCandidate.mapCoefficients_comp (Algebra.ofId ℤ A) f).trans
    (congrArg originalCandidate.mapCoefficients (AlgHom.ext (fun x => f.commutes x)))

/-- Turn equality of candidates over a common algebra into an identity matrix comparison for descent
in Theorem 8.6. -/
private def identityComparisonOfEq {A : Type} [CommRing A] [Algebra ℤ A]
    {c d : CandidateDiagram spec A} (h : c = d) :
    {e : WholeDiagramMatrixComparison c.toSemantic d.toSemantic // ∀ v, e.matrices v = 1} := by
  cases h
  exact ⟨WholeDiagramMatrixComparison.refl c.toSemantic,
    fun v => congrFun (WholeDiagramMatrixComparison.refl_matrices c.toSemantic) v⟩

/-- The same integral data restrict to both charts, giving identity transitions for Proposition 7.9.
-/
private def overlapIdentity (r l : localCover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (overlapTest r l)
    letI : Algebra ℤ (S r l) := SHIGURE.globalSectionsAlgebra (overlapTest r l)
    {e : OriginalCoverComparison spec integralTest localCover point r l // ∀ v, e.matrices v = 1} := by
  letI := SHIGURE.globalSectionsAlgebra (chartTest r)
  letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
  letI := SHIGURE.globalSectionsAlgebra (chartTest l)
  letI : Algebra ℤ (R l) := SHIGURE.globalSectionsAlgebra (chartTest l)
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r l)
  letI : Algebra ℤ (S r l) := SHIGURE.globalSectionsAlgebra (overlapTest r l)
  let a := SHIGURE.specOverPointEquiv (overlapTest r l) (R r)
    (pairLeft integralTest localCover r l ≫ affineTest (chartTest r))
  let b := SHIGURE.specOverPointEquiv (overlapTest r l) (R l)
    (pairRight integralTest localCover r l ≫ affineTest (chartTest l))
  let c := (spec.chartPointCandidateEquiv (point r)).mapCoefficients a
  let d := (spec.chartPointCandidateEquiv (point l)).mapCoefficients b
  have ha : c = originalCandidate.mapCoefficients (Algebra.ofId ℤ (S r l)) :=
    (congrArg (fun C : CandidateDiagram spec (R r) => C.mapCoefficients a) (point_read r)).trans
      (constantRestriction a)
  have hb : d = originalCandidate.mapCoefficients (Algebra.ofId ℤ (S r l)) :=
    (congrArg (fun C : CandidateDiagram spec (R l) => C.mapCoefficients b) (point_read l)).trans
      (constantRestriction b)
  exact identityComparisonOfEq (ha.trans hb.symm)

/-- An actual original chart on both members, with the geometric identity
transition on the entire chosen coordinate family. -/
def originalPairwise : RawPairwiseGL spec integralTest localCover :=
  RawPairwiseGL.ofIdentityComparisons spec integralTest localCover point
    (fun r l => (overlapIdentity r l).val) (fun r l v => (overlapIdentity r l).property v)

/-- Specialize the identity transition to the unique sort to simplify the sign compatibility test in
Theorem 8.6. -/
private theorem transition_one (r l : localCover.I₀) (v : spec.shape.Vertex) :
    letI := SHIGURE.globalSectionsAlgebra (overlapTest r l)
    letI : Algebra ℤ (S r l) := SHIGURE.globalSectionsAlgebra (overlapTest r l)
    (originalPairwise.comparison r l).matrices v () = 1 :=
  congrFun ((overlapIdentity r l).property v) ()

/-- The identity representative at each original vertex. -/
abbrev a (v : spec.shape.Vertex) : Interpretation (spec.theory v) (spec.theory v) :=
  Interpretation.identity (spec.theory v)

/-- The preserving GL with the given sign in the actual original chart frame. -/
def sign (neg : Bool) (r : localCover.I₀) (v : spec.shape.Vertex) :
    ChartVertexGL originalPairwise originalPairwise r v v (a v) (fun _ => rfl) where
  matrices _ := if neg then -1 else 1
  total_comm _ _ _ i := nomatch i
  quantity_comm _ _ _ i := nomatch i

/-- Track the negative rank-one identity under both projection ring maps for descent in Proposition
7.9. -/
private theorem mapNegOne {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Matrix.GeneralLinearGroup.map f (-1 : Matrix.GeneralLinearGroup (Fin 1) A) = -1 := by
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, Units.val_neg, Units.val_one, Matrix.neg_apply, map_neg,
    Units.val_neg, Units.val_one, Matrix.neg_apply]
  fin_cases i
  fin_cases j
  simp

/-- Evaluate overlap sections via the common localization in the rationals for the sign test in
Theorem 8.6. -/
private def rationalTest : S two three →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp
      (pullback.lift overlapToTwo overlapToThree
        (overlapToTwo_triangle.trans overlapToThree_triangle.symm)).appTop.hom)

/-- Separate opposite signs by rational evaluation to refute compatibility of the mixed comparison
in Theorem 8.6. -/
private theorem one_ne_neg : (1 : S two three) ≠ -1 := by
  intro h
  have h' := congrArg (fun x => rationalTest x) h
  change rationalTest 1 = rationalTest (-1) at h'
  rw [map_one, map_neg, map_one] at h'
  norm_num at h'

/-- The actual nonidentity cross GL gives the original compatibility square
on every test, via its explicit geometric matrix products. -/
theorem sign_overlap_positive (r l : localCover.I₀) (v : spec.shape.Vertex) :
    ChartVertexOverlapMatrix originalPairwise originalPairwise v v (a v) (fun _ => rfl)
      (fun i => sign true i v) r l () := by
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r l)
  letI : Algebra ℤ (S r l) := SHIGURE.globalSectionsAlgebra (overlapTest r l)
  unfold ChartVertexOverlapMatrix
  dsimp only [rankCastGL, sign]
  simp only [if_true, transition_one r l v, mapNegOne, one_mul, mul_one]

/-- The chart GL obtained by changing the target sign on the first cover member. -/
abbrev mixedSign (r : localCover.I₀) (v : spec.shape.Vertex) :=
  sign (match v with
    | false => true
    | true => (show Fin 2 from r) == (1 : Fin 2)) r v

/-- Two individually preserving rank-one GL maps with opposite signs fail
the actual geometric overlap condition, detected on the D(6) rational test. -/
theorem sign_overlap_negative :
    ¬ ChartVertexOverlapMatrix originalPairwise originalPairwise true true (a true) (fun _ => rfl)
      (fun r => mixedSign r true) two three () := by
  letI := SHIGURE.globalSectionsAlgebra (overlapTest two three)
  letI : Algebra ℤ (S two three) := SHIGURE.globalSectionsAlgebra (overlapTest two three)
  intro h
  unfold ChartVertexOverlapMatrix at h
  have leftSign : ((show Fin 2 from two) == 1) ≠ true := by decide
  have rightSign : ((show Fin 2 from three) == 1) = true := by decide
  dsimp only [rankCastGL, mixedSign, sign] at h
  simp only [if_neg leftSign, if_pos rightSign, transition_one two three true, map_one,
    mapNegOne, mul_one] at h
  apply one_ne_neg
  have entry := congrArg (fun G : Matrix.GeneralLinearGroup (Fin 1) (S two three) => G.val 0 0) h
  simpa only [Units.val_one, Units.val_neg, Matrix.neg_apply, Matrix.one_apply_eq] using entry

/-- Use the base-changed identity matrix to reduce the generator square to equal signs in Definition
8.5. -/
private theorem generator_one (r : localCover.I₀) :
    ((originalPairwise.chartNativeData r).edge edge).val.matrices () = 1 := by
  letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
  change (((spec.chartPointCandidateEquiv (point r)).data.matrices edge).toNatural).matrices () = 1
  rw [StateMatrices.matrices_toNatural, point_read]
  ext i j
  change (originalData.matrices edge).map (Algebra.ofId ℤ (R r)).toRingHom () i j = _
  rw [StateMatrices.map_apply]
  fin_cases i
  fin_cases j
  simp [originalData]

/-- The identity theory isomorphism at each original vertex. -/
abbrev α (v : spec.shape.Vertex) : spec.theory v ≅ spec.theory v := Iso.refl _
/-- The representative induces the prescribed theory isomorphism. -/
theorem ha (v : spec.shape.Vertex) : Theory.ofInterpretation (a v) = (α v).hom :=
  Theory.ofInterpretation_id _
/-- The original theory square for the rank-one generator. -/
theorem q :
    Theory.ofInterpretation (spec.interpretation edge) ≫ (α true).hom =
      (α false).hom ≫ Theory.ofInterpretation (spec.interpretation edge) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The original generator commutes with the same signed GL at both ends. -/
theorem sign_generator_positive (r : localCover.I₀) :
    ChartGeneratorMatrixSquare originalPairwise originalPairwise r edge edge (a false) (a true)
      (fun _ => rfl) (fun _ => rfl) (α false) (α true) (ha false) (ha true) q
      (sign true r false) (sign true r true) := by
  intro s
  cases s
  let G := ((-1 : Matrix.GeneralLinearGroup (Fin 1) (R r)) : Matrix (Fin 1) (Fin 1) (R r))
  let H := ((originalPairwise.chartNativeData r).edge edge).val.matrices ()
  change G * H = H * G
  change G * ((originalPairwise.chartNativeData r).edge edge).val.matrices () =
    ((originalPairwise.chartNativeData r).edge edge).val.matrices () * G
  rw [generator_one, Matrix.mul_one, Matrix.one_mul]

/-- Replacing just the target GL by the opposite sign rejects the actual
original generator square on the same diagram and the same cover member. -/
theorem sign_generator_negative :
    ¬ ChartGeneratorMatrixSquare originalPairwise originalPairwise two edge edge (a false) (a true)
      (fun _ => rfl) (fun _ => rfl) (α false) (α true) (ha false) (ha true) q
      (mixedSign two false) (mixedSign two true) := by
  intro h
  have bad := h ()
  let G := ((-1 : Matrix.GeneralLinearGroup (Fin 1) (R two)) : Matrix (Fin 1) (Fin 1) (R two))
  change (1 : Matrix _ _ (R two)) * ((originalPairwise.chartNativeData two).edge edge).val.matrices () =
    ((originalPairwise.chartNativeData two).edge edge).val.matrices () * G at bad
  rw [generator_one, Matrix.mul_one, Matrix.one_mul] at bad
  apply one_ne_neg
  have entry := congrArg (fun A : Matrix (Fin 1) (Fin 1) (R two) =>
    (pullback.fst (localCover.f two) (localCover.f three)).appTop.hom (A 0 0)) bad
  simpa only [G, Units.val_one, Units.val_neg, Matrix.neg_apply, Matrix.one_apply_eq, map_one, map_neg] using entry

/-- The uniform sign gives the actual compatible endpoint on every test. -/
theorem sign_overlap_allTests (v : spec.shape.Vertex) :
    PolynomialMixedCompatible (spec.equation v) (spec.equation v) (spec.rank v) (spec.rank v)
      (spec.degree v).toSheaf (spec.degree v).toSheaf localCover
      (originalPairwise.vertexData v) (originalPairwise.vertexData v) (a v)
      (fun r => (originalPairwise.chartVertexEndpoint originalPairwise r v v (a v)
        (fun _ => rfl) (sign true r v)).toChange) :=
  (originalPairwise.chartVertexEndpoint_compatible_iff_matrices originalPairwise v v (a v)
    (fun _ => rfl) (fun r => sign true r v)).2 (fun r l s => by cases s; exact sign_overlap_positive r l v)

/-- Changing only the target sign over D(2) breaks the actual endpoint compatibility on D(6). -/
theorem sign_overlap_actual_negative :
    ¬ PolynomialMixedCompatible (spec.equation true) (spec.equation true) (spec.rank true) (spec.rank true)
      (spec.degree true).toSheaf (spec.degree true).toSheaf localCover
      (originalPairwise.vertexData true) (originalPairwise.vertexData true) (a true)
      (fun r => (originalPairwise.chartVertexEndpoint originalPairwise r true true (a true)
        (fun _ => rfl) (mixedSign r true)).toChange) := by
  intro compatible
  exact sign_overlap_negative ((originalPairwise.chartVertexEndpoint_compatible_iff_matrices originalPairwise
    true true (a true) (fun _ => rfl) (fun r => mixedSign r true)).1 compatible two three ())

/-- The uniform sign commutes with the same actual mixed sheaf generator. -/
theorem sign_generator_actual (r : localCover.I₀) :
    SheafPolynomialRawComparisonSquare (α false) (α true) (ha false) (ha true)
      (originalPairwise.edge edge r) (originalPairwise.edge edge r) q
      (originalPairwise.chartVertexEndpoint originalPairwise r false false (a false) (fun _ => rfl) (sign true r false),
       originalPairwise.chartVertexEndpoint originalPairwise r true true (a true) (fun _ => rfl) (sign true r true)) :=
  originalPairwise.chartGeneratorRawSquare_of_matrix originalPairwise r edge edge (a false) (a true)
    (fun _ => rfl) (fun _ => rfl) (α false) (α true) (ha false) (ha true) q
    (sign true r false) (sign true r true) (sign_generator_positive r)

/-- The same single target sign change breaks the actual square of the fixed original generator. -/
theorem sign_generator_actual_negative :
    ¬ SheafPolynomialRawComparisonSquare (α false) (α true) (ha false) (ha true)
      (originalPairwise.edge edge two) (originalPairwise.edge edge two) q
      (originalPairwise.chartVertexEndpoint originalPairwise two false false (a false) (fun _ => rfl) (mixedSign two false),
       originalPairwise.chartVertexEndpoint originalPairwise two true true (a true) (fun _ => rfl) (mixedSign two true)) := by
  intro square
  exact sign_generator_negative (originalPairwise.chartGeneratorMatrixSquare_of_rawSquare originalPairwise two
    edge edge (a false) (a true) (fun _ => rfl) (fun _ => rfl) (α false) (α true) (ha false) (ha true) q
    (mixedSign two false) (mixedSign two true) square)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.OriginalComparisonCoverExample
