import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonGeneratorSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuadraticCoverData

/-! # A rank-one original chart on the actual D(2), D(3) cover

The two retained scalar entries equal one. The actual generator is the
identity on one rank-one carrier. Two individually valid GL comparisons
give a square precisely when their signs agree on the indicated incidence.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.OriginalComparisonCoverExample

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedEndpointMatrices MvPolynomial
open SheafPolynomialTwoThreeDescentExamples QuadraticCoverExamples
open RawPairwiseGL PolynomialCandidateComparisonFrames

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

private abbrev spec : PolynomialDiagramSpec ℤ where
  shape := FiniteDiagramExamples.oneLoop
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
  parameterVertex _ := PUnit.unit
  parameterSort _ := ()
  EquationName := Unit
  equationFinite := inferInstanceAs (Finite Unit)
  UnitName := Unit
  unitFinite := inferInstanceAs (Finite Unit)
  extraEquation _ := X (.inr (.inr ⟨false, 0⟩)) - X (.inr (.inr ⟨true, 0⟩))
  unitValue _ := X (.inr (.inr ⟨false, 0⟩))

private abbrev z : spec.shape.Vertex := PUnit.unit
private abbrev loop : spec.shape.Edge := ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
private abbrev two : localCover.I₀ := (0 : Fin 2)
private abbrev three : localCover.I₀ := (1 : Fin 2)
private abbrev chartTest (r : localCover.I₀) := PolynomialEvaluationChart.coverTest integralTest localCover r
private abbrev R (r : localCover.I₀) : Type := Γ(localCover.X r, ⊤)
private abbrev S (r l : localCover.I₀) : Type := Γ(pullback (localCover.f r) (localCover.f l), ⊤)

private def originalData : spec.RawData ℤ where
  coefficients _ i := by
    rcases i with ⟨i, _, _⟩ | ⟨i, _, _⟩
    all_goals exact nomatch i
  matrices _ _ := 1
  parameters _ _ := 1

private abbrev parameterCoordinate (b : Bool) : spec.Coordinate :=
  .inr (.inr ⟨b, 0⟩)

private theorem parameterValue (b : Bool) : originalData.coordinates (parameterCoordinate b) = (1 : ℤ) := rfl

private def parameterPolynomial (b : Bool) : MvPolynomial spec.Coordinate ℤ :=
  X (parameterCoordinate b)

private theorem parameterEval (b : Bool) :
    MvPolynomial.aeval (R := ℤ) originalData.coordinates (parameterPolynomial b) = (1 : ℤ) :=
  (MvPolynomial.aeval_X (R := ℤ) originalData.coordinates (parameterCoordinate b)).trans (parameterValue b)

private theorem equationEval (i : spec.EquationName) :
    aeval originalData.coordinates (spec.extraEquation i) = 0 :=
  (map_sub (MvPolynomial.aeval (R := ℤ) originalData.coordinates)
    (parameterPolynomial false) (parameterPolynomial true)).trans
    ((congrArg₂ (fun a b : ℤ => a - b) (parameterEval false) (parameterEval true)).trans (sub_self 1))

private theorem unitEval (i : spec.UnitName) :
    (1 : ℤ) * aeval originalData.coordinates (spec.unitValue i) = 1 :=
  (congrArg (fun x : ℤ => 1 * x) (parameterEval false)).trans (one_mul 1)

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

private def point (r : localCover.I₀) : OriginalCoverPoint spec integralTest localCover r := by
  letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
  exact spec.chartPointCandidateEquiv.symm (originalCandidate.mapCoefficients (Algebra.ofId ℤ (R r)))

private theorem point_read (r : localCover.I₀) :
    letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
    spec.chartPointCandidateEquiv (point r) = originalCandidate.mapCoefficients (Algebra.ofId ℤ (R r)) := by
  letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
  exact spec.chartPointCandidateEquiv.apply_symm_apply _

private theorem constantRestriction {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →ₐ[ℤ] B) :
    (originalCandidate.mapCoefficients (Algebra.ofId ℤ A)).mapCoefficients f =
      originalCandidate.mapCoefficients (Algebra.ofId ℤ B) :=
  (originalCandidate.mapCoefficients_comp (Algebra.ofId ℤ A) f).trans
    (congrArg originalCandidate.mapCoefficients (AlgHom.ext (fun x => f.commutes x)))

private def identityComparisonOfEq {A : Type} [CommRing A] [Algebra ℤ A]
    {c d : CandidateDiagram spec A} (h : c = d) :
    {e : WholeDiagramMatrixComparison c.toSemantic d.toSemantic // ∀ v, e.matrices v = 1} := by
  cases h
  exact ⟨WholeDiagramMatrixComparison.refl c.toSemantic,
    fun v => congrFun (WholeDiagramMatrixComparison.refl_matrices c.toSemantic) v⟩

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

private theorem transition_one (r l : localCover.I₀) :
    letI := SHIGURE.globalSectionsAlgebra (overlapTest r l)
    letI : Algebra ℤ (S r l) := SHIGURE.globalSectionsAlgebra (overlapTest r l)
    (originalPairwise.comparison r l).matrices z () = 1 :=
  congrFun ((overlapIdentity r l).property z) ()

private abbrev a : Interpretation (spec.theory z) (spec.theory z) :=
  Interpretation.identity (spec.theory z)

private def sign (neg : Bool) (r : localCover.I₀) :
    ChartVertexGL originalPairwise originalPairwise r z z a (fun _ => rfl) where
  matrices _ := if neg then -1 else 1
  total_comm _ _ _ i := nomatch i
  quantity_comm _ _ _ i := nomatch i

private theorem mapNegOne {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Matrix.GeneralLinearGroup.map f (-1 : Matrix.GeneralLinearGroup (Fin 1) A) = -1 := by
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, Units.val_neg, Units.val_one, Matrix.neg_apply, map_neg,
    Units.val_neg, Units.val_one, Matrix.neg_apply]
  fin_cases i
  fin_cases j
  simp

private def rationalTest : S two three →+* ℚ :=
  overlapToRational.comp
    ((Scheme.ΓSpecIso (.of OverlapRing)).commRingCatIsoToRingEquiv.toRingHom.comp
      (pullback.lift overlapToTwo overlapToThree
        (overlapToTwo_triangle.trans overlapToThree_triangle.symm)).appTop.hom)

private theorem one_ne_neg : (1 : S two three) ≠ -1 := by
  intro h
  have h' := congrArg (fun x => rationalTest x) h
  change rationalTest 1 = rationalTest (-1) at h'
  rw [map_one, map_neg, map_one] at h'
  norm_num at h'

/-- The actual nonidentity cross GL gives the original compatibility square
on every test, via its explicit geometric matrix products. -/
theorem sign_overlap_positive (r l : localCover.I₀) :
    ChartVertexOverlapMatrix originalPairwise originalPairwise z z a (fun _ => rfl)
      (sign true) r l () := by
  letI := SHIGURE.globalSectionsAlgebra (overlapTest r l)
  letI : Algebra ℤ (S r l) := SHIGURE.globalSectionsAlgebra (overlapTest r l)
  unfold ChartVertexOverlapMatrix
  dsimp only [rankCastGL, sign]
  simp only [if_true, transition_one r l, mapNegOne, one_mul, mul_one]

private abbrev mixedSign (r : localCover.I₀) :=
  sign ((show Fin 2 from r) == (1 : Fin 2)) r

/-- Two individually preserving rank-one GL maps with opposite signs fail
the actual geometric overlap condition, detected on the D(6) rational test. -/
theorem sign_overlap_negative :
    ¬ ChartVertexOverlapMatrix originalPairwise originalPairwise z z a (fun _ => rfl)
      mixedSign two three () := by
  letI := SHIGURE.globalSectionsAlgebra (overlapTest two three)
  letI : Algebra ℤ (S two three) := SHIGURE.globalSectionsAlgebra (overlapTest two three)
  intro h
  unfold ChartVertexOverlapMatrix at h
  have leftSign : ((show Fin 2 from two) == 1) ≠ true := by decide
  have rightSign : ((show Fin 2 from three) == 1) = true := by decide
  dsimp only [rankCastGL, mixedSign, sign] at h
  simp only [if_neg leftSign, if_pos rightSign, transition_one two three, map_one,
    mapNegOne, mul_one] at h
  apply one_ne_neg
  have entry := congrArg (fun G : Matrix.GeneralLinearGroup (Fin 1) (S two three) => G.val 0 0) h
  simpa only [Units.val_one, Units.val_neg, Matrix.neg_apply, Matrix.one_apply_eq] using entry

private theorem generator_one (r : localCover.I₀) :
    ((originalPairwise.chartNativeData r).edge loop).val.matrices () = 1 := by
  letI : Algebra ℤ (R r) := SHIGURE.globalSectionsAlgebra (chartTest r)
  change (((spec.chartPointCandidateEquiv (point r)).data.matrices loop).toNatural).matrices () = 1
  rw [StateMatrices.matrices_toNatural, point_read]
  ext i j
  change (originalData.matrices loop).map (Algebra.ofId ℤ (R r)).toRingHom () i j = _
  rw [StateMatrices.map_apply]
  fin_cases i
  fin_cases j
  simp [originalData]

private abbrev α : spec.theory z ≅ spec.theory z := Iso.refl _
private theorem ha : Theory.ofInterpretation a = α.hom := Theory.ofInterpretation_id _
private theorem q :
    Theory.ofInterpretation (spec.interpretation loop) ≫ α.hom =
      α.hom ≫ Theory.ofInterpretation (spec.interpretation loop) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The original generator commutes with the same signed GL at both ends. -/
theorem sign_generator_positive (r : localCover.I₀) :
    ChartGeneratorMatrixSquare originalPairwise originalPairwise r loop loop a a
      (fun _ => rfl) (fun _ => rfl) α α ha ha q (sign true r) (sign true r) := by
  intro s
  cases s
  let G := ((-1 : Matrix.GeneralLinearGroup (Fin 1) (R r)) : Matrix (Fin 1) (Fin 1) (R r))
  let H := ((originalPairwise.chartNativeData r).edge loop).val.matrices ()
  change G * H = H * G
  change G * ((originalPairwise.chartNativeData r).edge loop).val.matrices () =
    ((originalPairwise.chartNativeData r).edge loop).val.matrices () * G
  rw [generator_one, Matrix.mul_one, Matrix.one_mul]

/-- Replacing just the target GL by the opposite sign rejects the actual
original generator square on the same diagram and the same cover member. -/
theorem sign_generator_negative :
    ¬ ChartGeneratorMatrixSquare originalPairwise originalPairwise two loop loop a a
      (fun _ => rfl) (fun _ => rfl) α α ha ha q (sign false two) (sign true two) := by
  intro h
  have bad := h ()
  let G := ((-1 : Matrix.GeneralLinearGroup (Fin 1) (R two)) : Matrix (Fin 1) (Fin 1) (R two))
  change G * ((originalPairwise.chartNativeData two).edge loop).val.matrices () =
    ((originalPairwise.chartNativeData two).edge loop).val.matrices () * (1 : Matrix _ _ (R two)) at bad
  rw [generator_one, Matrix.mul_one, Matrix.one_mul] at bad
  apply one_ne_neg
  have entry := congrArg (fun A : Matrix (Fin 1) (Fin 1) (R two) =>
    (pullback.fst (localCover.f two) (localCover.f three)).appTop.hom (A 0 0)) bad.symm
  simpa only [G, Units.val_one, Units.val_neg, Matrix.neg_apply, Matrix.one_apply_eq, map_one, map_neg] using entry

/-- The positive matrix test installs compatibility of the same actual
endpoint on every test of the given fppf cover. -/
theorem sign_overlap_allTests :
    PolynomialMixedCompatible (spec.equation z) (spec.equation z) (spec.rank z) (spec.rank z)
      (spec.degree z).toSheaf (spec.degree z).toSheaf localCover
      (originalPairwise.vertexData z) (originalPairwise.vertexData z) a
      (fun r => (originalPairwise.chartVertexEndpoint originalPairwise r z z a
        (fun _ => rfl) (sign true r)).toChange) :=
  (originalPairwise.chartVertexEndpoint_compatible_iff_matrices originalPairwise z z a
    (fun _ => rfl) (sign true)).2 (fun r l s => by cases s; exact sign_overlap_positive r l)

/-- The same positive generator test gives the whole square of the actual
mixed sheaf generator, using the same endpoint at both incidences. -/
theorem sign_generator_actual (r : localCover.I₀) :
    SheafPolynomialRawComparisonSquare α α ha ha (originalPairwise.edge loop r)
      (originalPairwise.edge loop r) q
      (originalPairwise.chartVertexEndpoint originalPairwise r z z a (fun _ => rfl) (sign true r),
       originalPairwise.chartVertexEndpoint originalPairwise r z z a (fun _ => rfl) (sign true r)) :=
  originalPairwise.chartGeneratorRawSquare_of_matrix originalPairwise r loop loop a a
    (fun _ => rfl) (fun _ => rfl) α α ha ha q (sign true r) (sign true r) (sign_generator_positive r)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.OriginalComparisonCoverExample
