import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartGL
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramDataExamples
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisNonlinearExamples

/-! # A genuine GL comparison changes an original unit value

The example uses the existing nonlinear lawful model, the existing
state negation with identity on the fixed parameter and observation-value
sorts, and a one-generator diagram. Two retained parameters in the
same rank-one sort must be equal, and the first must be a unit. Both predicates
survive every invertible change of that common basis over every coefficient
algebra.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidateChangingUnitExample

open MvPolynomial PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
open GeneralQuadraticExamples ActualModelExamples PolynomialBasisNonlinearExamples

/-- A one-generator diagram with the existing nonlinear model's Law,
equality of two retained parameters on the same rank-one carrier, and the
first parameter as its unit polynomial. -/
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
  sharedSorts _ := MovingPrimitiveBasicExamples.fixedData.fixedSorts
  sharedRanks _ _ _ := rfl
  FixedBlock := Unit
  fixedBlockFinite := inferInstance
  fixedVertex _ := PUnit.unit
  fixedSignature _ := MovingPrimitiveBasicExamples.fixedSignature
  fixedNames _ := MovingPrimitiveBasicExamples.fixedNames
  fixedRank _ _ := 1
  fixedRanks _ _ := rfl
  fixedData _ := MovingPrimitiveBasicExamples.fixedNatural
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark i := nomatch i
  Parameter := Bool
  parameterFinite := inferInstance
  parameterVertex _ := PUnit.unit
  parameterSort _ := SortName.state
  EquationName := Unit
  equationFinite := inferInstance
  UnitName := Unit
  unitFinite := inferInstance
  extraEquation _ := X (.inr (.inr ⟨false, (0 : Fin 1)⟩)) - X (.inr (.inr ⟨true, (0 : Fin 1)⟩))
  unitValue _ := X (.inr (.inr ⟨false, (0 : Fin 1)⟩))

/-- The sole coordinate of a retained parameter in the common state sort. -/
private def parameterCoordinate (p : Bool) : signedSpec.Coordinate :=
  .inr (.inr ⟨p, (0 : Fin 1)⟩)

/-- The equation is the difference of the two original scalar coordinates. -/
private theorem equationPolynomial (i : signedSpec.EquationName) :
    signedSpec.extraEquation i = X (parameterCoordinate false) - X (parameterCoordinate true) := rfl

/-- The unit locus reads the first retained scalar coordinate. -/
private theorem unitPolynomial (i : signedSpec.UnitName) :
    signedSpec.unitValue i = X (parameterCoordinate false) := rfl

section BasisInvariance

variable {R : Type} [CommRing R] [Algebra ℤ R]

/-- The scalar of the common rank-one comparison is its unit determinant. -/
private def stateScale (G : signedSpec.ComparisonMatrices R) : Rˣ :=
  Matrix.GeneralLinearGroup.det (G PUnit.unit SortName.state)

omit [Algebra ℤ R] in
/-- The unit determinant of the actual rank-one matrix is its only entry. -/
private theorem stateScale_val (G : signedSpec.ComparisonMatrices R) :
    (stateScale G : R) = (G PUnit.unit SortName.state).val (0 : Fin 1) (0 : Fin 1) :=
  Matrix.det_fin_one _

omit [Algebra ℤ R] in
/-- Both parameters transform by the very same entry of the actual
forward matrix in the raw coordinate action. -/
private theorem parameter_changeChart (x : signedSpec.RawData R)
    (G : signedSpec.ComparisonMatrices R) (p : Bool) :
    (x.changeChart G).parameters p (0 : Fin 1) =
      (stateScale G : R) * x.parameters p (0 : Fin 1) := by
  change (G PUnit.unit).natural.app R SortName.state (x.parameters p) (0 : Fin 1) = _
  rw [stateScale_val]
  let A : Matrix (Fin 1) (Fin 1) R := (G PUnit.unit SortName.state).val
  have reads := PolynomialBasisFamily.natural_app (sig := ActualModelExamples.signature)
    (G PUnit.unit) R SortName.state (x.parameters p) (0 : Fin 1)
  change _ = ∑ j : Fin 1, algebraMap R R (A 0 j) * x.parameters p j at reads
  simpa only [Fin.sum_univ_one, Algebra.algebraMap_self, RingHom.id_apply] using reads

/-- Evaluate the original extra equation before imposing either condition. -/
private theorem raw_equationValue (x : signedSpec.RawData R) (i : signedSpec.EquationName) :
    aeval x.coordinates (signedSpec.extraEquation i) =
      x.parameters false (0 : Fin 1) - x.parameters true (0 : Fin 1) := by
  rw [equationPolynomial, map_sub, aeval_X, aeval_X]
  rfl

/-- Evaluate the original unit polynomial before imposing either condition. -/
private theorem raw_unitValue (x : signedSpec.RawData R) (i : signedSpec.UnitName) :
    aeval x.coordinates (signedSpec.unitValue i) = x.parameters false (0 : Fin 1) := by
  rw [unitPolynomial, aeval_X]
  rfl

/-- Both original predicates are comparison invariant on every coefficient
algebra. The stronger statement works on all raw arrays and all basis
families, so no admissibility or previously certified endpoint is used. -/
theorem extraConditions_invariant (x : signedSpec.RawData R)
    (G : signedSpec.ComparisonMatrices R) (i : signedSpec.EquationName) (j : signedSpec.UnitName) :
    (aeval (x.changeChart G).coordinates (signedSpec.extraEquation i) = 0 ↔
      aeval x.coordinates (signedSpec.extraEquation i) = 0) ∧
    (IsUnit (aeval (x.changeChart G).coordinates (signedSpec.unitValue j)) ↔
      IsUnit (aeval x.coordinates (signedSpec.unitValue j))) := by
  constructor
  · rw [raw_equationValue, raw_equationValue, sub_eq_zero, sub_eq_zero,
      parameter_changeChart, parameter_changeChart]
    exact ⟨(stateScale G).isUnit.mul_left_cancel, congrArg ((stateScale G : R) * ·)⟩
  · rw [raw_unitValue, raw_unitValue, parameter_changeChart]
    exact Units.isUnit_units_mul (stateScale G) _

end BasisInvariance

/-- An actual lawful quadratic model and its identity arrows, with the
same specified scalar at both retained coordinates on its rank-one state carrier. -/
def signedData (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds)
    (value : ℤ) : NaturalDiagramData signedSpec ℤ where
  models _ := A
  bounds _ := bounded
  edge _ := ⟨identityLinearStateFamily ℤ _, identityLinearStateFamily_preserves ℤ A⟩
  shared _ := by
    intro S inst alg s hs x j
    rfl
  parameters _ _ := value

/-- The original scalar is the unit-polynomial reading of the whole
independent natural diagram. -/
private theorem signedData_unitValue
    (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds)
    (value : ℤ) (i : signedSpec.UnitName) :
    aeval (signedData A bounded value).coordinates (signedSpec.unitValue i) = value := by
  exact raw_unitValue (signedData A bounded value).readout i

/-- Any common value of the two retained parameters satisfies the
original extra equation independently of unit admissibility. -/
private theorem signedData_equationValue
    (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds)
    (value : ℤ) (i : signedSpec.EquationName) :
    aeval (signedData A bounded value).coordinates (signedSpec.extraEquation i) = 0 := by
  change aeval (signedData A bounded value).readout.coordinates (signedSpec.extraEquation i) = 0
  rw [raw_equationValue]
  exact sub_self value

/-- The state basis changes sign while the two original shared sorts keep
their identity bases. -/
private def stateSignBasis : PolynomialBasisFamily ℤ (fun _ : signature.SortType => 1)
  | .state => minusBasis SortName.state
  | .parameter | .value => 1

/-- Matrix lemma for Definition 8.5. Negating states and fixing the parameter and value sorts makes
the same basis change usable in both comparison directions. -/
private theorem stateSignBasis_inv : stateSignBasis⁻¹ = stateSignBasis := by
  funext s
  change (stateSignBasis s)⁻¹ = stateSignBasis s
  cases s
  · exact congrFun minusBasis_inv SortName.state
  · exact inv_one
  · exact inv_one

/-- Both sorts selected by the prescribed fixed reduct have identity GL. -/
private theorem stateSignBasis_fixed (s : MovingPrimitiveBasicExamples.fixedSignature.SortType) :
    stateSignBasis (MovingPrimitiveBasicExamples.fixedNames.val.onSort s) = 1 := by
  cases s <;> rfl

/-- Every original shared carrier retains its identity GL. -/
private theorem stateSignBasis_shared (s : signature.SortType)
    (h : s ∈ MovingPrimitiveBasicExamples.fixedData.fixedSorts) : stateSignBasis s = 1 := by
  obtain ⟨b, rfl⟩ := h
  exact stateSignBasis_fixed b

/-- On the variable state sort the actual matrix acts by negation. -/
private theorem stateSignBasis_apply (S : Type) [CommRing S] [Algebra ℤ S]
    (x : Fin 1 → S) (j : Fin 1) :
    stateSignBasis.natural.app S SortName.state x j = -x j := by
  have same : stateSignBasis.natural.app S SortName.state x j =
      minusBasis.natural.app S SortName.state x j := by
    rw [PolynomialBasisFamily.natural_app (sig := signature),
      PolynomialBasisFamily.natural_app (sig := signature)]
    rfl
  exact same.trans (minusBasis_apply S SortName.state x j)

/-- The existing independent nonlinear model, conjugated by the state-only
basis change with the original shared and fixed carriers intact. -/
private def stateSignModel : NaturalModel ℤ theory (fun _ => 1) := model.changeBasis stateSignBasis

/-- The fixed coefficient witness coerces to the original actual reduct on
every coefficient algebra, with the same zero primitive. -/
private theorem fixedAt (A : NaturalModel ℤ theory (fun _ => 1))
    (fixed : FixedPolynomialReduct MovingPrimitiveBasicExamples.fixedData.sourceNames.val
      MovingPrimitiveBasicExamples.fixedData.sourceRanks A.val MovingPrimitiveBasicExamples.fixedData.data)
    (S : Type) [CommRing S] [Algebra ℤ S] :
    MovingPrimitiveBasicExamples.fixedNames.val.restrict ((A.evaluate S).obj) =
      ((MovingPrimitiveBasicExamples.fixedNatural.baseChange (algebraMap ℤ ℤ)).toStructure S) := by
  rw [Algebra.algebraMap_self, NaturalStructure.baseChange_id]
  exact (fixedPolynomialReduct_iff_actual_reduct
    MovingPrimitiveBasicExamples.fixedData.sourceNames.val
    MovingPrimitiveBasicExamples.fixedData.sourceRanks A.val MovingPrimitiveBasicExamples.fixedData.data).1
    fixed S

/-- Both signs supply complete independent semantic objects for the same
original finite equation-and-unit locus with the same fixed reduct. -/
def signedDiagram (A : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1))
    (bounded : A.val.HasDegreeBounds BoundedPrimitiveBasicExamples.quadraticBounds)
    (fixed : FixedPolynomialReduct MovingPrimitiveBasicExamples.fixedData.sourceNames.val
      MovingPrimitiveBasicExamples.fixedData.sourceRanks A.val MovingPrimitiveBasicExamples.fixedData.data)
    (value : ℤˣ) : SemanticDiagram signedSpec ℤ where
  toNaturalDiagramData := signedData A bounded value
  relations r := nomatch r
  fixed _ S _ _ := fixedAt A fixed S
  equations i := signedData_equationValue A bounded value i
  units i :=
    (signedData_unitValue A bounded value i).symm ▸ Units.isUnit value

/-- Source for the unit test of Definition 8.5. The bounded quadratic model with its prescribed
reduct realizes unit one before state negation. -/
def positive : SemanticDiagram signedSpec ℤ := signedDiagram ActualModelExamples.model
  BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds MovingPrimitiveBasicExamples.source_fixed 1

/-- The actual conjugate nonlinear model in the second frame, with fixed
data preserved by identity GL on the whole prescribed fixed vocabulary. -/
def negative : SemanticDiagram signedSpec ℤ := signedDiagram stateSignModel
  (ActualModelExamples.natural.changeBasis_hasDegreeBounds stateSignBasis
    BoundedPrimitiveBasicExamples.quadraticBounds
    BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds)
  (model.changeBasis_fixedPolynomialReduct stateSignBasis MovingPrimitiveBasicExamples.fixedNames
    MovingPrimitiveBasicExamples.fixedData.sourceRanks MovingPrimitiveBasicExamples.fixedData.data
    MovingPrimitiveBasicExamples.source_fixed stateSignBasis_fixed) (-1)

/-- State negation and identity on both fixed sorts give the actual whole
comparison, including every primitive, generator and parameter equation. -/
def signComparison : WholeDiagramMatrixComparison positive negative where
  matrices _ := stateSignBasis
  shared_source _ s h := stateSignBasis_shared s h
  shared_target _ s h := stateSignBasis_shared s h
  total_comm v S _ _ op xs := by
    have h := (NaturalLinearModelIso.ofBasis ActualModelExamples.model stateSignBasis).total_comm S op xs
    change stateSignBasis⁻¹.natural.app S (signature.totalArity op).output
      ((model.evaluate S).obj.total op xs) =
      (stateSignModel.evaluate S).obj.total op (xs.map (stateSignBasis⁻¹.natural.app S)) at h
    rw [stateSignBasis_inv] at h
    exact h
  quantity_comm v S _ _ q xs := by
    have h := (NaturalLinearModelIso.ofBasis ActualModelExamples.model stateSignBasis).quantity_comm S q xs
    change stateSignBasis⁻¹.natural.app S (signature.quantityArity q).output
      ((model.evaluate S).obj.quantity q xs) =
      (stateSignModel.evaluate S).obj.quantity q (xs.map (stateSignBasis⁻¹.natural.app S)) at h
    rw [stateSignBasis_inv] at h
    exact h
  fixed _ S _ _ s x :=
    PolynomialBasisFamily.natural_app_eq_self stateSignBasis _ (stateSignBasis_fixed s) S x
  square _ S _ _ s x := rfl
  parameter _ S _ _ := by
    funext j
    change stateSignBasis.natural.app S SortName.state (fun _ => algebraMap ℤ S 1) j =
      algebraMap ℤ S (-1)
    rw [stateSignBasis_apply, map_neg]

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

/-- The same independently lawful model and the same identity generator
with both original retained values zero. -/
def zeroParameters : NaturalDiagramData signedSpec ℤ :=
  signedData ActualModelExamples.model BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds 0

/-- The zero parameter record satisfies the same extra equality but fails
the unit condition, so it cannot be read from any full candidate. -/
theorem zeroParameters_rejected :
    aeval zeroParameters.readout.coordinates (signedSpec.extraEquation ()) = 0 ∧
      ¬ ∃ c : CandidateDiagram signedSpec ℤ, c.data = zeroParameters.readout := by
  refine ⟨signedData_equationValue _ _ 0 (), ?_⟩
  rintro ⟨c, h⟩
  have value : aeval zeroParameters.readout.coordinates (signedSpec.unitValue ()) = 0 :=
    signedData_unitValue _ _ 0 ()
  have inverse := c.unitEquation ()
  rw [h, value, mul_zero] at inverse
  exact zero_ne_one inverse

end SHIGURE.ConstrainedChanges.PolynomialCandidateChangingUnitExample
