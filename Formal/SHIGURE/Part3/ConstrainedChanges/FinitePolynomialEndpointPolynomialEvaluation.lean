import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointAffineEquivalence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # Polynomial evaluation on the actual extracted endpoint coordinates

The evaluation reads the original native hom/inverse matrix entries directly.
Its formula on the generated chart follows from the proved object round trip.
Finite equality and unit conditions then produce the existing ordinary affine
quotient chart, with unique unit inverse variables. This file treats the
point assertion on each original theory/index component; comparison invariance
and the original full comparison groupoid are retained by the later consumer.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointEvaluation

open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange
  FinitePolynomialEndpointAffine

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (n : (P.signature v).SortType → ℕ) (B : NaturalModel R (P.theory v) n)
  {S : Type u} [CommRing S] [Algebra (BaseRing (R := R) P) S]

/-- Coordinate polynomials use the identical coefficient-ring instance as
the original endpoint-identification chart. -/
abbrev CoordinatePolynomial :=
  @MvPolynomial (Fin (coordinateCount P v n)) (BaseRing (R := R) P)
    (inferInstance : CommRing (BaseRing (R := R) P)).toCommSemiring

variable {q s t : ℕ} (evaluation : Fin q → CoordinatePolynomial (R := R) P v n)

/-- Polynomial evaluation on independent native isomorphisms uses the
actual extracted full forward and inverse entries, before any subset test. -/
def nativeEvaluation (α : NativeEndpointIso P v n B (S := S)) : Fin q → S :=
  fun j => MvPolynomial.aeval
    (fun i => isoValues P v n B α ((coordinateEnumeration P v n).symm i)) (evaluation j)

/-- The same generated chart tuple evaluates to the actual independent
native value. The formula is derived internally from the full object round trip. -/
theorem nativeEvaluation_formula (x : (chart (R := R) P v n B).Point (R := S)) :
    nativeEvaluation P v n B evaluation (pointIso P v n B x) =
      fun j => MvPolynomial.aeval x.val (evaluation j) := by
  have coordinates := congrArg (fun y : (chart (R := R) P v n B).Point (R := S) => y.val)
    (pointOfIso_pointIso P v n B x)
  funext j
  exact congrArg (fun z : Fin (coordinateCount P v n) → S =>
    MvPolynomial.aeval z (evaluation j)) coordinates

variable
  (equations : Fin s → @MvPolynomial (Fin q) (BaseRing (R := R) P)
    (inferInstance : CommRing (BaseRing (R := R) P)).toCommSemiring)
  (units : Fin t → @MvPolynomial (Fin q) (BaseRing (R := R) P)
    (inferInstance : CommRing (BaseRing (R := R) P)).toCommSemiring)

/-- The original native condition is evaluated directly on the extracted
isomorphism; it contains all stated finite equalities and unit conditions. -/
def NativeCondition (α : NativeEndpointIso P v n B (S := S)) : Prop :=
  nativeEvaluation P v n B evaluation α ∈ PolynomialEvaluationChart.valueLocus equations units S

/-- Substitute the actual polynomial evaluation into the equality and
unit conditions while keeping every generated endpoint equation. -/
def conditionalChart : PolynomialEvaluationChart (BaseRing (R := R) P) :=
  PolynomialEvaluationChart.pullback (chart (R := R) P v n B).equation evaluation equations units

/-- The point predicate is exactly the original base equations together
with the specified evaluated equalities and units. -/
def goodPointEquiv :
    (conditionalChart P v n B evaluation equations units).Point (R := S) ≃
      {x : (chart (R := R) P v n B).Point (R := S) //
        (fun j => MvPolynomial.aeval x.val (evaluation j)) ∈
          PolynomialEvaluationChart.valueLocus equations units S} where
  toFun x := by
    have h := (PolynomialEvaluationChart.pullback_pointCondition
      (chart (R := R) P v n B).equation evaluation equations units x.val).mp x.property
    exact ⟨⟨x.val,⟨h.1,fun i => Fin.elim0 i⟩⟩,h.2⟩
  invFun x :=
    ⟨x.val.val,(PolynomialEvaluationChart.pullback_pointCondition
      (chart (R := R) P v n B).equation evaluation equations units x.val.val).mpr
        ⟨x.val.property.1,x.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- The actual original endpoint isomorphisms satisfying the stated
polynomial evaluation conditions are precisely the generated affine-chart points. -/
def conditionalPointIsoEquiv :
    (conditionalChart P v n B evaluation equations units).Point (R := S) ≃
      {α : NativeEndpointIso P v n B (S := S) //
        NativeCondition P v n B evaluation equations units α} :=
  (goodPointEquiv P v n B evaluation equations units).trans
    ((pointIsoEquiv P v n B).subtypeEquiv (fun x => by
      change _ ↔ nativeEvaluation P v n B evaluation (pointIso P v n B x) ∈ _
      rw [nativeEvaluation_formula]))

/-- The ordinary coordinate quotient ring represents every conditional
native identification on this component; adjoined unit inverses are unique. -/
def conditionalRingPointIsoEquiv :
    ((conditionalChart P v n B evaluation equations units).CoordinateRing →ₐ[BaseRing (R := R) P] S) ≃
      {α : NativeEndpointIso P v n B (S := S) //
        NativeCondition P v n B evaluation equations units α} :=
  (conditionalChart P v n B evaluation equations units).pointEquiv.trans
    (conditionalPointIsoEquiv P v n B evaluation equations units)

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointEvaluation
