import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineExamplesFiniteLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointAbsoluteReadout

/-! # Original identities and shared parameter evaluation on their charts -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples.MarkedEndpoint

open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates GeneralQuadraticExamples PolynomialTotalTerminals
  FinitePolynomialDiagramComparisonExamples ActualModelExamples
  FinitePolynomialEndpointAbsolute FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine FinitePolynomialEndpointEvaluation PolynomialNaturalMaps

/-- The quadratic instance of Definition 8.5 has one vertex, shared by the two mutually inverse
generators and used to fix the endpoint. -/
abbrev vertex : quadraticSpec.shape.Vertex := ()

/-- The quadratic data of Definition 8.5 assign rank one to each sort, fixing the matrix sizes
for the endpoint identification. -/
abbrev endpointRank := quadraticSpec.rank vertex

/-- For Construction 8.8 the example fixes the model of the sign diagram at its unique vertex
as the common target of the identifications. -/
abbrev endpointModel := fullSignDiagram.models vertex

/-- The quadratic candidate ring over ℤ supplies the coefficients for the endpoint coordinates
in the affine chart after Corollary 8.9. -/
abbrev CoefficientRing := BaseRing (R := ℤ) quadraticSpec

/-- In this instance of Construction 8.8, a semantic quadratic diagram over ℤ carries an
isomorphism from its vertex model to the fixed sign model. -/
abbrev OriginalEndpoint :=
  SemanticEndpointObject (S := ℤ) quadraticSpec vertex endpointRank endpointModel

/-- Use the empty relation type at the quadratic vertex to form the marked natural models in this
instance of Definition 8.5. -/
local instance : IsEmpty (quadraticSpec.theory vertex).signature.Rel :=
  quadraticSpec.relationEmpty vertex
/-- Use the quadratic signature's absence of partial operations in Definition 8.5 to interpret the
sign and identity maps on natural models. -/
local instance : IsEmpty (quadraticSpec.theory vertex).signature.Partial :=
  quadraticSpec.partialEmpty vertex
/-- Take natural models over the integers for the total quadratic theory to compose the sign
identification of Construction 8.8. -/
local instance : Category (NaturalModels ℤ (quadraticSpec.theory vertex)) :=
  @NaturalModels.instCategory ℤ inferInstance (quadraticSpec.theory vertex)
    (quadraticSpec.relationEmpty vertex) (quadraticSpec.partialEmpty vertex)

/-- For equal natural models of fixed rank, equality transport fixes each vector, simplifying the
endpoint map of Construction 8.8. -/
private theorem fixedRankEqToIso_apply {T : Theory.{0}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {A B : NaturalModel ℤ T rank}
    (h : A = B) (s : T.signature.SortType) (x : Fin (rank s) → ℤ) :
    (eqToIso (congrArg (fun M => (⟨rank,M⟩ : NaturalModels ℤ T)) h)).hom.val.app ℤ s x = x := by
  cases h
  rfl

/-- Apply identity base change over the integers to identify the fixed sign model with the target
required by Construction 8.8. -/
private theorem endpointAtIdentityModel :
    endpointModel = endpointModel.baseChange (algebraMap ℤ ℤ) := by
  rw [Algebra.algebraMap_self, NaturalModel.baseChange_id]

/-- Recover the original target endpoint after the identity coefficient change. -/
def endpointAtIdentity :
    SemanticEndpointIso (S := ℤ) quadraticSpec vertex endpointRank endpointModel fullSignDiagram :=
  eqToIso (congrArg (fun M =>
    (⟨endpointRank,M⟩ : NaturalModels ℤ (quadraticSpec.theory vertex))) endpointAtIdentityModel)

/-- For the fixed endpoint in Construction 8.8, the rank is unchanged by identity base change.
This reduces the transported map on ℤ-vectors to its input. -/
theorem endpointAtIdentity_apply (s : SortName) (v : Fin 1 → ℤ) :
    endpointAtIdentity.hom.val.app ℤ s v = v :=
  fixedRankEqToIso_apply endpointAtIdentityModel s v

/-- The native state of the original external sign identification on the
identity theory component, with its fixed target extended along ℤ → ℤ. -/
def endpointAtSign :
    SemanticEndpointIso (S := ℤ) quadraticSpec vertex endpointRank endpointModel quadraticSemantic :=
  naturalModelCategoryIso parameterSignIso ≪≫ endpointAtIdentity

/-- For the signed endpoint in Construction 8.8, removing the identity base change reduces the
action on ℤ-vectors to the given sign isomorphism. -/
theorem endpointAtSign_apply (s : SortName) (v : Fin 1 → ℤ) :
    endpointAtSign.hom.val.app ℤ s v = parameterSignIso.hom.app ℤ s v := by
  rw [endpointAtSign, Iso.trans_hom, NaturalModels.comp_apply, endpointAtIdentity_apply]
  rfl

/-- The target example for Construction 8.8 pairs the sign diagram with the identification
induced by identity base change over ℤ. -/
def targetEndpoint : OriginalEndpoint := ⟨fullSignDiagram, endpointAtIdentity⟩

/-- The source example for Construction 8.8 uses the parameter sign isomorphism to identify the
quadratic diagram's vertex with the fixed model. -/
def sourceEndpoint : OriginalEndpoint := ⟨quadraticSemantic, endpointAtSign⟩

/-- For the quadratic example of Corollary 8.9, the coefficient and matrix coordinates recover
a marked diagram over ℤ before imposing the evaluation condition. -/
abbrev absoluteEquiv :=
  absolutePointEquiv (S := ℤ) quadraticSpec vertex endpointRank endpointModel

/-- Evaluate the actual forward entry on the rank-one shared parameter sort. -/
def parameterEvaluation :
    Fin 1 → CoordinatePolynomial (R := ℤ) quadraticSpec vertex endpointRank :=
  fun _ => MvPolynomial.X (coordinateEnumeration quadraticSpec vertex endpointRank
    (.inl ⟨SortName.parameter, (0 : Fin 1), (0 : Fin 1)⟩))

/-- Use one variable over the quadratic coefficient ring to express both finite conditions of the
chart after Corollary 8.9. -/
private abbrev ValuePolynomial :=
  @MvPolynomial (Fin 1) CoefficientRing (inferInstance : CommRing CoefficientRing).toCommSemiring

/-- The finite equation after Corollary 8.9 is `X - 1 = 0` in this example. Extend its
coefficients from ℤ to test the shared parameter on the chart. -/
def chartEquation : Fin 1 → ValuePolynomial :=
  fun j => MvPolynomial.map (algebraMap ℤ CoefficientRing) (parameterEquation j)

/-- For the unit condition after Corollary 8.9, extend the chosen polynomial `X` from ℤ to the
candidate ring to test the same parameter for invertibility. -/
def chartUnit : Fin 1 → ValuePolynomial :=
  fun j => MvPolynomial.map (algebraMap ℤ CoefficientRing) (parameterUnit j)

/-- The original marked equation and unit describe the absolute chart locus
over every test algebra of the original coefficient ring. -/
theorem chart_locus_iff {S : Type} [CommRing S] [Algebra CoefficientRing S]
    (v : Fin 1 → S) :
    v ∈ PolynomialEvaluationChart.valueLocus (k := CoefficientRing) chartEquation chartUnit S ↔
      v ∈ PolynomialEvaluationChart.valueLocus parameterEquation parameterUnit S := by
  have equation (i : Fin 1) :
      MvPolynomial.aeval v (chartEquation i) = MvPolynomial.aeval v (parameterEquation i) := by
    simp only [chartEquation, parameterEquation, map_sub, map_one,
      MvPolynomial.map_X, MvPolynomial.aeval_X]
  have unit (i : Fin 1) :
      MvPolynomial.aeval v (chartUnit i) = MvPolynomial.aeval v (parameterUnit i) := by
    simp only [chartUnit, parameterUnit, MvPolynomial.map_X, MvPolynomial.aeval_X]
  change ((∀ i, MvPolynomial.aeval v (chartEquation i) = 0) ∧
    ∀ i, IsUnit (MvPolynomial.aeval v (chartUnit i))) ↔
    (∀ i, MvPolynomial.aeval v (parameterEquation i) = 0) ∧
    ∀ i, IsUnit (MvPolynomial.aeval v (parameterUnit i))
  simp only [equation, unit]

/-- Before the evaluation test after Corollary 8.9, an integral point records a quadratic
candidate and the coordinates of its endpoint identification. -/
abbrev AbsoluteMarkedPoint :=
  AbsolutePoint (S := ℤ) quadraticSpec vertex endpointRank endpointModel

/-- For equation (8.1), evaluate the forward parameter entry using the algebra structure on ℤ
supplied by the point's own coefficient map. -/
def parameterValue (x : AbsoluteMarkedPoint) : Fin 1 → ℤ :=
  letI : Algebra CoefficientRing ℤ := x.1.toRingHom.toAlgebra
  fun j => MvPolynomial.aeval x.2.val (parameterEvaluation j)

/-- Test the marked forward entry against the image of one under a rank-one linear family using the
basis formula of Lemma 8.4. -/
private theorem parameterMatrix_eq_markedCarrier
    (H : NaturalLinearStateFamily ℤ id endpointRank endpointRank) :
    H.matrices SortName.parameter (0 : Fin 1) (0 : Fin 1) =
      H.app ℤ SortName.parameter (fun _ => 1) (0 : Fin 1) := by
  let j : ULift.{0} (Fin 1) := ⟨0⟩
  have basis : (Pi.single j (1 : ℤ)) = fun _ => (1 : ℤ) := by
    funext i
    rw [Subsingleton.elim i j]
    simp
  have h := matrix_basis (H SortName.parameter) ℤ j j
  rw [Algebra.algebraMap_self, RingHom.id_apply, basis] at h
  exact h

/-- In the chart after Corollary 8.9, the rank-one basis calculation of Lemma 8.4 reduces the
recovered parameter entry to the endpoint map applied to one. -/
theorem chart_value_of_original (y : OriginalEndpoint) :
    parameterValue (absoluteEquiv.symm y) =
      fun _ => y.2.hom.val.app ℤ SortName.parameter (fun _ => 1) (0 : Fin 1) := by
  let p := absoluteEquiv.symm y
  letI : Algebra CoefficientRing ℤ := p.1.toRingHom.toAlgebra
  have forward := absolutePointEquiv_symm_forward quadraticSpec vertex endpointRank endpointModel y
  funext j
  change MvPolynomial.aeval p.2.val (parameterEvaluation j) = _
  rw [parameterEvaluation, MvPolynomial.aeval_X]
  change pointForward quadraticSpec vertex endpointRank endpointModel p.2
    SortName.parameter (0 : Fin 1) (0 : Fin 1) = _
  rw [forward, parameterMatrix_eq_markedCarrier]

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine.FullOriginalExamples.MarkedEndpoint
