import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticSchemeRecord
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramExample
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalQuadraticOne

/-! # An integer chart with a signed endpoint and a scalar Law

## Implementation notes

Keep the same quadratic diagram, edge, external sign, value one,
equation and unit. Only the scalar in Definition 6.1 changes.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLawExample.Conditional

open FinitePolynomialConditionalAffine DiagramLaws
open FullOriginalExamples FullOriginalExamples.MarkedEndpoint

open CategoryTheory CategoryTheory.Limits MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates GeneralQuadraticExamples PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals FinitePolynomialDiagramComparisonExamples
  ActualModelExamples FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAbsolute
  FinitePolynomialEndpointAffine FinitePolynomialEndpointEvaluation

/-- The original quadratic family indexed by its singleton translation. -/
private abbrev family := fun _ : Discrete PUnit.{1} => quadraticSpec
/-- Chart data for Corollary 8.9. The singleton translation uses the quadratic shape so changing the
scalar Law leaves the signed endpoint unchanged. -/
private abbrev shape := quadraticSpec.shape
/-- Each translation has the same original diagram shape. -/
private abbrev same := fun _ : Discrete PUnit.{1} => (rfl : quadraticSpec.shape = shape)
/-- The original singleton diagram index and its shared data. -/
private abbrev original := constantOriginalDiagramIndex quadraticSpec (Discrete PUnit.{1})

/-- Impose the same scalar Law at the sole translation. -/
private abbrev laws (n : ℤ) := fun _ : Discrete PUnit.{1} => constraints n

/-- The original diagram with the coefficient test imposed. -/
private abbrev compiled (n : ℤ) := fun i => ((laws n) i).compile

local notation "G" => indexedSemanticGroupoid (R := ℤ) family shape same original
local notation "B₀" => fixedAtTest (S := ℤ) fixed
local notation "F" => FinitePolynomialConditional.endpoint (R := ℤ) family shape same original homEdge
  EndpointChoice.source

/-- Assemble a same-theory native identification using the owning unit.
The models are abstract here so their structures are not unfolded by readout. -/
private def nativeTotalIso (T : PolynomialTheory.{0}) (A B : NaturalModels ℤ T.obj)
    (e : @CategoryTheory.Iso
      ((polynomialTotalSemantics ℤ).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics ℤ).obj ⟨Opposite.op T⟩).str A B) :
    (⟨T,A⟩ : TotalCategory (polynomialTotalSemantics ℤ)) ≅ ⟨T,B⟩ :=
  (show TotalEndpointIso (polynomialTotalSemantics ℤ) ⟨T,A⟩ ⟨T,B⟩ from
    { theoryIso := Iso.refl _
      stateIso := e ≪≫ (polynomialCoefficientFamily.theoryUnit (CommRingCat.of ℤ) T).app B }).toIso

/-- The given sign identifies the actual source with the fixed model
after scalar extension along the identity of the integers. -/
private def sign :
    letI := G
    (F).obj sourceDiagram ≅ B₀ :=
  letI := G
  Core.isoMk (nativeTotalIso (diagramPolynomialTheory quadraticSpec ())
    ⟨quadraticSpec.rank (), quadraticSemantic.models ()⟩
    ⟨endpointRank, endpointModel.baseChange (algebraMap ℤ ℤ)⟩ endpointAtSign)

section Tests

variable (n : ℤ)

local notation "J₀" => DiagramLaws.index (laws n) original
local notation "G₀" => indexedSemanticGroupoid (R := ℤ) (compiled n) shape same J₀
local notation "F₀" => FinitePolynomialConditional.endpoint (R := ℤ) (compiled n) shape same J₀ homEdge
  EndpointChoice.source
local notation "read" => chartEndpointObjectEquiv (S := ℤ) (compiled n) shape same J₀ homEdge
  EndpointChoice.source fixed

/-- The constant polynomial at every original theory component
of the quadratic chart in Corollary 8.9. -/
private def constantOne (i : Discrete PUnit.{1})
    (τ : diagramPolynomialTheory ((compiled n) i)
      (originalVertexFromShape (compiled n) shape same i (selectedVertex shape homEdge .source)) ≅ fixed.of.base) :
    Fin 1 → ComponentPolynomial (compiled n) shape same homEdge .source fixed i τ :=
  fun _ => 1

/-- The chart formula on the whole independent endpoint groupoid,
including all external theory identifications. -/
private theorem one_formula :
    letI := G₀
    let ev : EndpointFiber F₀ B₀ ⥤ Discrete (Fin 1 → ℤ) :=
      (Functor.const _).obj (Discrete.mk (fun _ => 1))
    ∀ x, (ev.obj (read x)).as =
      chartValue (S := ℤ) (compiled n) shape same homEdge .source fixed (constantOne n) x := by
  letI := G₀
  intro ev x
  rcases x with ⟨i, τ, f, z⟩
  letI : Algebra (BaseRing (R := ℤ) ((compiled n) i)) ℤ := f.toRingHom.toAlgebra
  funext j
  change (1 : ℤ) = MvPolynomial.aeval z.val (1 : ComponentPolynomial (compiled n) shape same homEdge .source fixed i τ)
  exact (map_one _).symm

/-- The actual affine point bijection with the signed endpoint fixed. -/
private def chart :=
  letI := G
  letI := G₀
  let ev : EndpointFiber F₀ B₀ ⥤ Discrete (Fin 1 → ℤ) :=
    (Functor.const _).obj (Discrete.mk (fun _ => 1))
  schemeSolutions (S := ℤ) (laws n) original homEdge .source fixed (constantOne n)
    parameterEquation parameterUnit ev (one_formula n)

end Tests

/-- The source record carries the sign on its external identification. -/
private def signed :
    letI := G
    EndpointFiber ((indexedModels (R := ℤ) (laws 2) original).ι ⋙ F) B₀ :=
  letI := G
  endpointFiberObj _ _ ⟨sourceDiagram, model_test.1⟩ sign

/-- Corollary 8.9. An actual affine point recovers the full signed record
for the doubling Law, including its external identification. -/
theorem signed_lift :
    letI := G
    ∃ p, (chart 2 p).fst = signed := by
  letI := G
  let y := (chart 2).symm ⟨signed, ⟨⟨fun _ => 1, marked_target_value_locus⟩⟩, Iso.refl _⟩
  refine ⟨y, ?_⟩
  unfold y
  rw [Equiv.apply_symm_apply]

/-- Corollary 8.9. Keeping even the same underlying diagram is
impossible if the coefficient of the scalar Law changes to one. -/
theorem no_signed_lift :
    letI := G
    ∀ p, (chart 1 p).fst.fst.obj.2 ≠ quadraticSemantic := by
  letI := G
  intro p h
  apply model_test.2
  rw [← h]
  exact (chart 1 p).fst.fst.property

end SHIGURE.ConstrainedChanges.DiagramLawExample.Conditional
