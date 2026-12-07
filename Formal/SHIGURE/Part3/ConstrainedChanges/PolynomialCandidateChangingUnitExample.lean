import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartGL
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisNonlinearExamples

/-! # A genuine GL comparison changes an original unit value

The example uses the existing nonlinear lawful model, the existing
negation basis and a one-generator diagram. The retained rank-one
parameter satisfies x² = 1 and is a unit in both frames.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateChangingUnitExample

open MvPolynomial PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open GeneralQuadraticExamples ActualModelExamples PolynomialBasisNonlinearExamples

/-- A one-generator diagram with the existing nonlinear model's Law,
a sign-invariant equation and the parameter as its unit polynomial. -/
def signedSpec : PolynomialDiagramSpec ℤ where
  shape := FiniteDiagramExamples.oneLoop
  signature _ := ActualModelExamples.signature
  sortFinite _ := quadraticSpec.sortFinite ()
  totalFinite _ := quadraticSpec.totalFinite ()
  quantityFinite _ := inferInstanceAs (Finite Unit)
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName _ := Unit
  lawFinite _ := inferInstance
  equation _ := BoundedPrimitiveBasicExamples.validEquations
  rank _ _ := 1
  degree _ := BoundedPrimitiveBasicExamples.quadraticBounds
  interpretation _ := Interpretation.identity ActualModelExamples.theory
  relationTyping r := nomatch r
  sharedSorts _ := ∅
  sharedRanks _ _ _ := rfl
  FixedBlock := Empty
  fixedBlockFinite := inferInstance
  fixedVertex f := nomatch f
  fixedSignature f := nomatch f
  fixedNames f := nomatch f
  fixedRank f := nomatch f
  fixedRanks f := nomatch f
  fixedData f := nomatch f
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark i := nomatch i
  Parameter := Unit
  parameterFinite := inferInstance
  parameterVertex _ := PUnit.unit
  parameterSort _ := SortName.state
  EquationName := Unit
  equationFinite := inferInstance
  UnitName := Unit
  unitFinite := inferInstance
  extraEquation _ := X (.inr (.inr ⟨(), (0 : Fin 1)⟩)) ^ 2 - 1
  unitValue _ := X (.inr (.inr ⟨(), (0 : Fin 1)⟩))

/-- The original retained state parameter at its sole coordinate. -/
private def parameterCoordinate : signedSpec.Coordinate :=
  .inr (.inr ⟨(), (0 : Fin 1)⟩)

/-- The equation uses the square of the retained scalar coordinate. -/
private theorem equationPolynomial (i : signedSpec.EquationName) :
    signedSpec.extraEquation i = X parameterCoordinate ^ 2 - 1 := rfl

/-- The unit locus reads the retained scalar coordinate itself. -/
private theorem unitPolynomial (i : signedSpec.UnitName) :
    signedSpec.unitValue i = X parameterCoordinate := rfl

/-- An actual lawful quadratic model and its identity arrows, with the
specified scalar coordinate on its rank-one state carrier. -/
def signedData (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds)
    (value : ℤ) : NaturalDiagramData signedSpec ℤ where
  models _ := A
  bounds _ := bounded
  edge _ := ⟨identityLinearStateFamily ℤ _, identityLinearStateFamily_preserves ℤ A⟩
  shared _ := by intro S inst alg s hs; exact False.elim hs
  parameters _ _ := value

/-- The original scalar is the unit-polynomial reading of the whole
independent natural diagram. -/
private theorem signedData_unitValue
    (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds)
    (value : ℤ) (i : signedSpec.UnitName) :
    aeval (signedData A bounded value).coordinates (signedSpec.unitValue i) = value := by
  rw [unitPolynomial, aeval_X]
  rfl

/-- The original equation is satisfied by every scalar squaring to one. -/
private theorem squarePolynomial_vanishes {I : Type} (z : I → ℤ) (i : I)
    (square : (z i) ^ 2 = 1) :
    aeval z ((X i : MvPolynomial I ℤ) ^ 2 - 1) = 0 := by
  rw [map_sub, map_pow, aeval_X, map_one, square, sub_self]

/-- Both signs supply complete independent semantic objects for the same
original finite equation-and-unit locus. -/
def signedDiagram (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds)
    (value : ℤˣ) (square : (value : ℤ) ^ 2 = 1) : SemanticDiagram signedSpec ℤ where
  toNaturalDiagramData := signedData A bounded value
  relations r := nomatch r
  fixed f := nomatch f
  equations i := by
    rw [equationPolynomial]
    exact squarePolynomial_vanishes (signedData A bounded value).coordinates parameterCoordinate square
  units i :=
    (signedData_unitValue A bounded value i).symm ▸ Units.isUnit value

/-- The original nonlinear model in the first frame. -/
def positive : SemanticDiagram signedSpec ℤ := signedDiagram ActualModelExamples.model
  BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds 1 (by norm_num)

/-- The actual conjugate nonlinear model in the second frame. -/
def negative : SemanticDiagram signedSpec ℤ := signedDiagram changedModel
  (ActualModelExamples.natural.changeBasis_hasDegreeBounds minusBasis
    BoundedPrimitiveBasicExamples.quadraticBounds
    BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds) (-1) (by norm_num)

/-- The same invertible negation at each sort gives the actual whole
comparison, including all primitive, generator and parameter equations. -/
def signComparison : WholeDiagramMatrixComparison positive negative where
  matrices _ := minusBasis
  shared_source _ _ h := False.elim h
  shared_target _ _ h := False.elim h
  total_comm v S _ _ op xs := by
    have h := (NaturalLinearModelIso.ofBasis ActualModelExamples.model minusBasis).total_comm S op xs
    simpa only [NaturalLinearModelIso.ofBasis, PolynomialBasisFamily.toNaturalIso, minusBasis_inv] using h
  quantity_comm v S _ _ q xs := by
    have h := (NaturalLinearModelIso.ofBasis ActualModelExamples.model minusBasis).quantity_comm S q xs
    simpa only [NaturalLinearModelIso.ofBasis, PolynomialBasisFamily.toNaturalIso, minusBasis_inv] using h
  fixed f := nomatch f
  square _ S _ _ s x := rfl
  parameter _ S _ _ := by
    funext j
    change minusBasis.natural.app S SortName.state (fun _ => algebraMap ℤ S 1) j =
      algebraMap ℤ S (-1)
    rw [minusBasis_apply, map_neg]

/-- The actual sign comparison computes the entire destination coefficient
readout, using the general GL recovery theorem. -/
theorem signComparison_changes_chart :
    positive.toCandidate.data.changeChart signComparison.matrices = negative.toCandidate.data := by
  let c := positive.toCandidate
  let d := negative.toCandidate
  have transport (C E : SemanticDiagram signedSpec ℤ) (left : C = positive) (right : E = negative) :
      ∃ a : WholeDiagramMatrixComparison C E, a.matrices = signComparison.matrices := by
    subst C
    subst E
    exact ⟨signComparison, rfl⟩
  obtain ⟨a, ha⟩ := transport c.toSemantic d.toSemantic
    (SemanticDiagram.toCandidate_toSemantic positive)
    (SemanticDiagram.toCandidate_toSemantic negative)
  exact (congrArg c.data.changeChart ha.symm).trans a.changeChart_eq

/-- The same unit polynomial evaluates to one in the source coordinates
and to minus one after the actual whole GL comparison. -/
theorem unitValue_changes :
    aeval positive.toCandidate.data.coordinates (signedSpec.unitValue ()) = 1 ∧
      aeval (positive.toCandidate.data.changeChart signComparison.matrices).coordinates
        (signedSpec.unitValue ()) = -1 := by
  constructor
  · exact signedData_unitValue ActualModelExamples.model
      BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds 1 ()
  · rw [signComparison_changes_chart]
    exact signedData_unitValue _ _ (-1) ()

/-- The destination candidate supplies the inverse of the newly read unit.
Both the value and its inverse now equal minus one. -/
theorem unitInverse_changes :
    positive.toCandidate.unitInverse () = 1 ∧
      negative.toCandidate.unitInverse () = -1 ∧
      negative.toCandidate.unitInverse () *
        aeval (positive.toCandidate.data.changeChart signComparison.matrices).coordinates
          (signedSpec.unitValue ()) = 1 := by
  have h := positive.toCandidate.unitEquation ()
  rw [unitValue_changes.1, mul_one] at h
  have h' := negative.toCandidate.unitEquation ()
  have value : aeval negative.toCandidate.data.coordinates (signedSpec.unitValue ()) = -1 :=
    signedData_unitValue _ _ (-1) ()
  rw [value] at h'
  have unit : IsUnit (-1 : ℤ) := Units.isUnit (-1 : ℤˣ)
  have same := unit.mul_right_cancel (h'.trans (show 1 = (-1 : ℤ) * (-1) by norm_num))
  exact ⟨h, same, by rw [same, unitValue_changes.2]; norm_num⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateChangingUnitExample
