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

abbrev vertex : quadraticSpec.shape.Vertex := ()
abbrev endpointRank := quadraticSpec.rank vertex
abbrev endpointModel := fullSignDiagram.models vertex
abbrev CoefficientRing := BaseRing (R := ℤ) quadraticSpec
abbrev OriginalEndpoint :=
  SemanticEndpointObject (S := ℤ) quadraticSpec vertex endpointRank endpointModel

local instance : IsEmpty (quadraticSpec.theory vertex).signature.Rel :=
  quadraticSpec.relationEmpty vertex
local instance : IsEmpty (quadraticSpec.theory vertex).signature.Partial :=
  quadraticSpec.partialEmpty vertex
local instance : Category (NaturalModels ℤ (quadraticSpec.theory vertex)) :=
  @NaturalModels.instCategory ℤ inferInstance (quadraticSpec.theory vertex)
    (quadraticSpec.relationEmpty vertex) (quadraticSpec.partialEmpty vertex)

private theorem fixedRankEqToIso_apply {T : Theory.{0}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {A B : NaturalModel ℤ T rank}
    (h : A = B) (s : T.signature.SortType) (x : Fin (rank s) → ℤ) :
    (eqToIso (congrArg (fun M => (⟨rank,M⟩ : NaturalModels ℤ T)) h)).hom.val.app ℤ s x = x := by
  cases h
  rfl

private theorem endpointAtIdentityModel :
    endpointModel = endpointModel.baseChange (algebraMap ℤ ℤ) := by
  rw [Algebra.algebraMap_self, NaturalModel.baseChange_id]

/-- Recover the original target endpoint after the identity coefficient change. -/
def endpointAtIdentity :
    SemanticEndpointIso (S := ℤ) quadraticSpec vertex endpointRank endpointModel fullSignDiagram :=
  eqToIso (congrArg (fun M =>
    (⟨endpointRank,M⟩ : NaturalModels ℤ (quadraticSpec.theory vertex))) endpointAtIdentityModel)

theorem endpointAtIdentity_apply (s : SortName) (v : Fin 1 → ℤ) :
    endpointAtIdentity.hom.val.app ℤ s v = v :=
  fixedRankEqToIso_apply endpointAtIdentityModel s v

/-- The native state of the original external sign identification on the
identity theory component, with its fixed target extended along ℤ → ℤ. -/
def endpointAtSign :
    SemanticEndpointIso (S := ℤ) quadraticSpec vertex endpointRank endpointModel quadraticSemantic :=
  naturalModelCategoryIso parameterSignIso ≪≫ endpointAtIdentity

theorem endpointAtSign_apply (s : SortName) (v : Fin 1 → ℤ) :
    endpointAtSign.hom.val.app ℤ s v = parameterSignIso.hom.app ℤ s v := by
  rw [endpointAtSign, Iso.trans_hom, NaturalModels.comp_apply, endpointAtIdentity_apply]
  rfl

def targetEndpoint : OriginalEndpoint := ⟨fullSignDiagram, endpointAtIdentity⟩
def sourceEndpoint : OriginalEndpoint := ⟨quadraticSemantic, endpointAtSign⟩

abbrev absoluteEquiv :=
  absolutePointEquiv (S := ℤ) quadraticSpec vertex endpointRank endpointModel

/-- Evaluate the actual forward entry on the rank-one shared parameter sort. -/
def parameterEvaluation :
    Fin 1 → CoordinatePolynomial (R := ℤ) quadraticSpec vertex endpointRank :=
  fun _ => MvPolynomial.X (coordinateEnumeration quadraticSpec vertex endpointRank
    (.inl ⟨SortName.parameter, (0 : Fin 1), (0 : Fin 1)⟩))

private abbrev ValuePolynomial :=
  @MvPolynomial (Fin 1) CoefficientRing (inferInstance : CommRing CoefficientRing).toCommSemiring

def chartEquation : Fin 1 → ValuePolynomial :=
  fun j => MvPolynomial.map (algebraMap ℤ CoefficientRing) (parameterEquation j)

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

abbrev AbsoluteMarkedPoint :=
  AbsolutePoint (S := ℤ) quadraticSpec vertex endpointRank endpointModel

def parameterValue (x : AbsoluteMarkedPoint) : Fin 1 → ℤ :=
  letI : Algebra CoefficientRing ℤ := x.1.toRingHom.toAlgebra
  fun j => MvPolynomial.aeval x.2.val (parameterEvaluation j)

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
