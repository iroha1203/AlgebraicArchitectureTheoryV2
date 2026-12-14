import Formal.SHIGURE.Part3.ConstrainedChanges.MarkedNativeConditionalExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamilyExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveConditionalRuleExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiberExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerSingleLedgerOperations
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeOriginalJointTransport
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-! # Whole independent solutions and retained conditional witnesses

The actual marked native readout is evaluated through the existing two-stage
strict presentation. Existing counterexamples are consumed at their original
record, endpoint, value and comparison types. The independent solution test
keeps a record outside the syntax image. Strictification retains the named
finish coefficient, and conditional projections retain genuine comparison
loops above a single chart point.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeConditionalRegressions

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges
open MarkedNativeExamples PolynomialEvaluationChart

/-- All independent marked native solutions, with every specified endpoint identification. -/
abbrev MarkedSolutions (side : EndpointChoice) :=
  ConditionalFiber (endpoint side) fixed (evaluation side) selected

/-- The existing two-stage presentation applied to the same actual marked native model arrow. -/
abbrev MarkedStrictSolutions (side : EndpointChoice) :=
  EvaluatedFiber ((strictEndpointPresentation (readout side) side fixed).functor ⋙ evaluation side) selected

/-- Every independently admissible marked solution, with all of its comparison arrows, has a strict displayed representative. -/
def markedStrictEquivalence (side : EndpointChoice) :
    MarkedStrictSolutions side ≌ MarkedSolutions side :=
  evaluatedPresentation (strictEndpointPresentation (readout side) side fixed) (evaluation side) selected

/-- Restoring a strict displayed solution keeps its original decorated record and its actual subset witness. -/
theorem markedStrictRestoration_components (side : EndpointChoice) (x : MarkedSolutions side) :
    ((markedStrictEquivalence side).inverse.obj x).fst.obj.fst.fst = x.fst.fst ∧
      ((markedStrictEquivalence side).inverse.obj x).snd.as = x.snd.as := ⟨rfl, rfl⟩

/-- A compatible comparison means the original decorated map and precisely the original endpoint equation. -/
abbrev MarkedCompatibleComparison (side : EndpointChoice) (x y : MarkedSolutions side) :=
  {γ : x.fst.fst ⟶ y.fst.fst // (endpoint side).map γ ≫ y.fst.iso.hom = x.fst.iso.hom}

/-- The first fiber retains all original compatible decorated comparisons, without faithfulness assumptions on the forgetful readout. -/
private def markedEndpointComparisonEquiv (side : EndpointChoice) (x y : MarkedSolutions side) :
    (x.fst ⟶ y.fst) ≃ MarkedCompatibleComparison side x y where
  toFun f := ⟨f.fst, endpointFiber_hom_condition _ fixed f⟩
  invFun γ := endpointFiberHom _ fixed γ.val γ.property
  left_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := Subtype.ext rfl

/-- The actual marked native conditional Hom set is exactly every original compatible decorated comparison. -/
def markedComparisonEquiv (side : EndpointChoice) (x y : MarkedSolutions side) :
    (x ⟶ y) ≃ MarkedCompatibleComparison side x y :=
  (evaluatedHomEquiv (evaluation side) selected x y).symm.trans
    (markedEndpointComparisonEquiv side x y)

/-- Distinct original compatible comparisons stay distinct after both actual conditional pullbacks. -/
theorem markedComparison_ne (side : EndpointChoice) (x y : MarkedSolutions side)
    (g h : MarkedCompatibleComparison side x y) (different : g ≠ h) :
    (markedComparisonEquiv side x y).symm g ≠ (markedComparisonEquiv side x y).symm h :=
  (markedComparisonEquiv side x y).symm.injective.ne different

/-- The positive actual native solution has a strict representative with the same original record and value one. -/
theorem accepted_strict_components (side : EndpointChoice) :
    ((markedStrictEquivalence side).inverse.obj (accepted side)).fst.obj.fst.fst = admittedZero side ∧
      ((markedStrictEquivalence side).inverse.obj (accepted side)).snd.as.val = 1 := ⟨rfl, rfl⟩

/-- The original singleton record cannot strictify internally, while actual-arrow expansion supplies a strict object. -/
theorem singleton_requires_expansion :
    IsEmpty (StrictEndpointFiber
      (Examples.oldSingletonRecord ⋙ source Examples.SingletonSetCategory)
        ⟨Examples.singletonSetObject true⟩) ∧
    Nonempty (StrictEndpointFiber
      (CategoricalPullback.π₂ Examples.oldSingletonRecord (𝟭 _) ⋙
        EndpointChoice.source.functor Examples.SingletonSetCategory)
          ⟨Examples.singletonSetObject true⟩) := by
  obtain ⟨available, impossible⟩ := Examples.original_records_need_not_strictify
  refine ⟨impossible, ?_⟩
  rcases available with ⟨x⟩
  exact ⟨(strictEndpointPresentation Examples.oldSingletonRecord .source
    ⟨Examples.singletonSetObject true⟩).inverse.obj x⟩

/-- A general evaluation map, rather than a subset, has both original Boolean lifts over its single candidate. -/
def twoLift (b : Bool) : Examples.TwoEvaluationLifts :=
  ⟨⟨PUnit.unit⟩, ⟨b⟩, Iso.refl _⟩

/-- The same candidate has two nonisomorphic lifts for the general two-to-one evaluation map. -/
theorem same_candidate_two_lifts :
    (twoLift false).fst = (twoLift true).fst ∧ ¬Nonempty (twoLift false ≅ twoLift true) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨e⟩
  have bad : false = true := Discrete.eq_of_hom e.hom.snd
  exact Bool.false_ne_true bad

/-- The actual independent conditional family contains a solution excluded by every expression of its given grammar. -/
theorem independent_solution_not_generated (b : ConditionalIntegerExamples.Base) :
    ∃ x : ConditionalIntegerExamples.conditional.obj ⟨b⟩,
      ∀ c : SyntaxGroupoid ConditionalIntegerExamples.presentation,
        c.as.as.candidate.eval ≠ x.fst.fst.obj :=
  ⟨ConditionalIntegerExamples.tripling b, ConditionalIntegerExamples.tripling_not_generated b⟩

/-- Nontrivial chart loops remain distinct on the original endpoint comparisons, before forgetting the evaluation witness. -/
theorem original_endpoint_loops_remain :
    ∃ x : CategoricalPullback ZeroCoordinate.semanticEvaluation
      (Discrete.functor (fun e : valueLocus ZeroCoordinate.emptyPolynomial
        ZeroCoordinate.emptyPolynomial Int => Discrete.mk e.val)),
      ∃ g h : x ⟶ x, g.fst ≠ h.fst := by
  obtain ⟨x, g, h, different⟩ := ZeroCoordinate.distinctConditionalLoops
  refine ⟨x, g, h, ?_⟩
  intro same
  exact different (CategoricalPullback.hom_ext same (Subsingleton.elim _ _))

section Finish

open PhaseLedger
variable (R : Type u) [CommRing R]

/-- The genuine single-ledger Part I model arrow is strictified using the same original record and evaluation. -/
def finishStrictEquivalence :
    EvaluatedFiber
      ((strictEndpointPresentation (finishSingleLedgerChangeFunctor R) .target
        ⟨singleLedgerPartIModel R⟩).functor ⋙ finishSingleLedgerEvaluation R) (finishUnitValues R) ≌
      FinishSingleLedgerUnitFiber R :=
  evaluatedPresentation (strictEndpointPresentation (finishSingleLedgerChangeFunctor R) .target
    ⟨singleLedgerPartIModel R⟩) (finishSingleLedgerEvaluation R) (finishUnitValues R)

/-- Every independent strict single-ledger solution retains its original named record, repaired coefficient, and actual value witness. -/
theorem finish_strict_record_rho_value (x : FinishSingleLedgerUnitFiber R) :
    let y := (finishStrictEquivalence R).inverse.obj x
    y.fst.obj.fst.fst = x.fst.fst ∧
      (y.fst.obj.fst.fst.toCandidate R).val.rho = 1 ∧ y.snd.as = x.snd.as :=
  ⟨rfl, (finishSingleLedgerUnit_repaired R x).1, rfl⟩

/-- Scalar transport followed by the same strictification retains the repaired coefficient of the actual transported record. -/
theorem finish_strict_baseChange_rho {S : Type u} [CommRing S]
    (f : R →+* S) (x : FinishSingleLedgerUnitFiber R) :
    let y := (finishStrictEquivalence S).inverse.obj ((finishSingleLedgerUnitBaseChange R f).obj x)
    (y.fst.obj.fst.fst.toCandidate S).val.rho = 1 :=
  (finishSingleLedgerUnit_repaired S ((finishSingleLedgerUnitBaseChange R f).obj x)).1

end Finish
end SHIGURE.ConstrainedChanges.NativeConditionalRegressions


/-! # Concrete independent parameter coherence and witness naturality tests

The same original public predicates accept the identity choices and reject
noncommuting permutation witnesses. Native unit/tower equations remain the
separate generated coherence statements.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport.IndependentPredicateExamples

open CategoryTheory CategoryTheory.Bicategory SHIGURE.SemanticChanges
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The original coefficient index is a nonempty terminal groupoid. -/
private abbrev Base := Discrete PUnit.{1}

/-- Test category for Definition 8.1. A terminal native base isolates the coherence conditions on
the permutation witnesses in the decoration fiber. -/
private abbrev Native := Discrete PUnit.{1}

/-- Fiber automorphisms are actual permutations of three independent points. -/
private abbrev Label := Equiv.Perm (Fin 3)

/-- The fiber has one object and all the original permutation comparisons. -/
private abbrev Fiber := SingleObj Label

/-- The actual constant native category family; no family coherence is supplied externally. -/
private def nativeFamily : Pseudofunctor (LocallyDiscrete Base) Cat.{0,0} :=
  ((Functor.const Base).obj (Cat.of Native)).toPseudoFunctor'

/-- The same constant decoration is defined over every original native object. -/
private def decoration : Pseudofunctor (LocallyDiscrete Nativeᵒᵖ) Cat.{0,0} :=
  ((Functor.const Nativeᵒᵖ).obj (Cat.of Fiber)).toPseudoFunctor'

/-- Constant identity parameter maps are strong transformations into the
actual pulled-back constant decoration, with their own coherence proved. -/
private def parameters (F : Native ⥤ Native) :
    decoration ⟶ F.op.toPseudoFunctor.comp decoration where
  app _ := (𝟭 Fiber).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by intros; rfl
  naturality_id := by intros; rfl
  naturality_comp := by intros; rfl

/-- A permutation is an original fiber isomorphism between the unique objects.
SingleObj composition is reversed multiplication, as in mathlib. -/
private def labelIso (p : Label) (x y : Fiber) : x ≅ y where
  hom := p
  inv := (p⁻¹ : Label)
  hom_inv_id := by change p⁻¹ * p = 1; exact inv_mul_cancel p
  inv_hom_id := by change p * p⁻¹ = 1; exact mul_inv_cancel p

/-- Independently vary only the prescribed original witness unit; the
coefficient parameter maps and original compositors stay literal identities. -/
private def data (p : Label) : ParameterData nativeFamily where
  decoration _ := decoration
  map f := parameters (nativeFamily.map f.toLoc).toFunctor
  unit _ _ := labelIso p _ _
  comp _ _ _ := labelIso 1 _ _

/-- The sole original coefficient object is available as an actual witness. -/
private def basePoint : Base := ⟨PUnit.unit⟩

/-- The original decorated record retains its full automorphism group. -/
private def point : Records decoration :=
  ⟨⟨(⟨PUnit.unit⟩ : Native), SingleObj.star Label⟩⟩

/-- Assemble an original record comparison from the same identity native
base comparison and the independently selected fiber permutation. -/
private def loop (p : Label) : point ⟶ point :=
  (Core.isoMk ((⟨Iso.refl point.of.base, labelIso p _ _⟩ :
    TotalEndpointIso decoration point.of point.of).toIso)).hom

/-- Swap the first two points, retaining the third point. -/
private def sigma : Label := Equiv.swap (0 : Fin 3) 1

/-- The independent original comparison is the cycle (0 1 2). -/
private def tau : Label := sigma * Equiv.swap (1 : Fin 3) 2

/-- The two actual permutations fail to commute, already at the point zero. -/
private theorem sigma_tau_noncommute : sigma * tau ≠ tau * sigma := by
  intro same
  have atZero := congrArg (fun p : Label => p (0 : Fin 3)) same
  exact (by decide : (sigma * tau) (0 : Fin 3) ≠ (tau * sigma) (0 : Fin 3)) atZero

/-- Positive instance of the PUBLIC independent ParameterCoherence predicate:
all five original fiber relations hold for the literal identity unit/compositor. -/
theorem parameterCoherence_positive : ParameterCoherence (data 1) := by
  constructor <;> intros <;> rfl

/-- Negative instance of the SAME independent predicate: the original
unit-naturality condition would force two independent permutations to commute. -/
theorem parameterCoherence_negative : ¬ ParameterCoherence (data sigma) := by
  intro coherent
  have relation := coherent.unit_natural basePoint (loop tau)
  have equation := eq_of_heq relation
  change sigma * tau = tau * sigma at equation
  exact sigma_tau_noncommute equation

/-- Use the actual identity comparison of the terminal native family. -/
private def nativeComparison : FamilyComparison nativeFamily nativeFamily :=
  FamilyComparison.identity nativeFamily

/-- Original context parameters are the independently specified identity
strong transformations, prior to any generated decorated comparison. -/
private def contextParameters : ∀ a,
    (data 1).decoration a ⟶
      (nativeComparison.app a).op.toPseudoFunctor.comp ((data 1).decoration a) :=
  fun _ => parameters (𝟭 Native)

/-- The original square witness can be chosen before imposing its fiber
naturality. The same permutation is specified at every coefficient/record. -/
private def squareWitness (p : Label) :
    OriginalContextWitness nativeComparison (data 1) (data 1) contextParameters :=
  fun _ _ => labelIso p _ _

/-- Positive instance of the PUBLIC independent OriginalContextFiberNatural
predicate, on all original records and all original permutation comparisons. -/
theorem fiberNatural_positive :
    OriginalContextFiberNatural nativeComparison (data 1) (data 1)
      contextParameters (squareWitness 1) := by
  intro a b f x y gamma
  rfl

/-- Negative instance of that SAME predicate, with the original square
witness changed while the native family, parameter data and gamma stay fixed. -/
theorem fiberNatural_negative :
    ¬ OriginalContextFiberNatural nativeComparison (data 1) (data 1)
      contextParameters (squareWitness sigma) := by
  intro natural
  have relation := natural (𝟙 basePoint) (loop tau)
  have equation := eq_of_heq relation
  change sigma * tau = tau * sigma at equation
  exact sigma_tau_noncommute equation

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport.IndependentPredicateExamples
