import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalAffineSchemePoints
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiberExamples

/-! # Distinct comparisons at the same relative spectrum point

The zero-coordinate example has a single coordinate tuple and independent
integer comparisons. Reading its tuple from a relative spectrum point
retains the two original comparison loops in Construction 8.8.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialEvaluationChart.ZeroCoordinate

open CategoryTheory CategoryTheory.Limits

/-- Give the empty coordinate tuple integer automorphisms to test whether Construction 8.8 retains
distinct comparisons at one spectrum point. -/
local instance : Groupoid Coordinates :=
  InducedCategory.groupoid (SingleObj (Multiplicative ℤ))
    (fun _ : Coordinates => SingleObj.star (Multiplicative ℤ))

/-- The equality-and-unit chart of the existing zero-coordinate example. -/
private abbrev zeroChart :=
  pullback emptyPolynomial emptyPolynomial emptyPolynomial emptyPolynomial

/-- The original conditional tuples with their integer comparisons. -/
private abbrev ConditionalCoordinates :=
  ChartPointGroupoid (S := ℤ) emptyPolynomial emptyPolynomial emptyPolynomial emptyPolynomial

/-- Equation (8.1) for the singleton endpoint and the empty value. -/
private abbrev OriginalFiber :=
  ConditionalFiber singletonEndpoint (Discrete.mk ()) semanticEvaluation
    (valueLocus emptyPolynomial emptyPolynomial ℤ)

/-- The spectrum point determined by the empty tuple and the identity
coefficient map in the original zero-coordinate chart. -/
def affineSpecPoint : specOver (k := ℤ) ℤ ⟶ zeroChart.schemeOverBase (R := ℤ) :=
  (zeroChart.affineSchemePointEquiv (R := ℤ) (S := ℤ)).symm
    ⟨AlgHom.id ℤ ℤ, ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩⟩

/-- The coordinate readout uses the new affine point equivalence. The
empty equations give the same tuple in the original test algebra ℤ. -/
private def affineSpecCoordinates : ConditionalCoordinates :=
  (⟨(zeroChart.affineSchemePointEquiv (R := ℤ) (S := ℤ) affineSpecPoint).2.val,
    ⟨fun i => i.elim0, fun i => i.elim0⟩⟩ : zeroChart.Point (R := ℤ))

/-- The same endpoint and evaluation as in the zero-coordinate comparison example. -/
private def endpointEvaluation : ConditionalCoordinates ≌ OriginalFiber :=
  polynomialConditionalEndpointEquivalence emptyPolynomial emptyPolynomial
    emptyPolynomial emptyPolynomial originalEndpointEquivalence semanticEvaluation
    (fun _ => funext fun i => i.elim0)

/-- The actual conditional solution evaluated at the spectrum point. -/
def affineSpecSolution : OriginalFiber :=
  endpointEvaluation.functor.obj affineSpecCoordinates

/-- The original integer comparison on the recovered coordinate point. -/
private def affineSpecCoordinateLoop (i : ℤ) : affineSpecCoordinates ⟶ affineSpecCoordinates :=
  InducedCategory.homMk ⟨Multiplicative.ofAdd i⟩

/-- Map an original comparison through the conditional endpoint presentation. -/
def affineSpecLoop (i : ℤ) : affineSpecSolution ⟶ affineSpecSolution :=
  endpointEvaluation.functor.map (affineSpecCoordinateLoop i)

/-- The original zero and one comparisons are still distinct at the same
evaluated spectrum point, even on the endpoint projection of Equation (8.1). -/
theorem distinctAffineSpecConditionalLoops :
    (affineSpecLoop 0).fst ≠ (affineSpecLoop 1).fst := by
  intro equal
  have loops : affineSpecLoop 0 = affineSpecLoop 1 :=
    CategoricalPullback.hom_ext equal (Subsingleton.elim _ _)
  have original : affineSpecCoordinateLoop 0 = affineSpecCoordinateLoop 1 :=
    endpointEvaluation.functor.map_injective loops
  have labels : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg (fun h : affineSpecCoordinates ⟶ affineSpecCoordinates => h.hom.hom) original
  exact (by decide : Multiplicative.ofAdd (0 : ℤ) ≠ Multiplicative.ofAdd (1 : ℤ)) labels

end SHIGURE.ConstrainedChanges.PolynomialEvaluationChart.ZeroCoordinate
