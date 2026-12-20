import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialEvaluationChart
import Formal.SHIGURE.Part6.ObservationSufficiency.CoefficientTests

/-! # Carrying every completion on a polynomial chart

Section 20.3. Variables include the parameters being tested and any
remaining entries of the proposed completion. The equations and unit
conditions themselves are allowed to have coefficients in the source ring.

## Implementation notes

Use the chart of Chapter 8, including its interpretation of inverse
variables. A complement is an assignment of the still unspecified
coordinates. Its admissibility is tested on the assembled tuple. The
only comparison needed before testing is equality of those raw tuples.
-/

noncomputable section
namespace SHIGURE.Query.CoefficientTests

open ConstrainedChanges MvPolynomial

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  (f : R →+* S) (P : PolynomialEvaluationChart R)

/-- Transport the polynomial tests themselves along the coefficient map. -/
@[simps]
def change : PolynomialEvaluationChart S where
  coordinateCount := P.coordinateCount
  equationCount := P.equationCount
  unitCount := P.unitCount
  equation i := MvPolynomial.map f (P.equation i)
  unitValue j := MvPolynomial.map f (P.unitValue j)

/-- The equation and unit tests of the chart survive any ring map. -/
theorem point_map (x : Fin P.coordinateCount → R) (hx : P.PointCondition x) :
    (change f P).PointCondition (f ∘ x) := by
  constructor
  · intro i
    exact (evaluate f x (P.equation i)).trans
      ((congrArg f (hx.1 i)).trans (map_zero f))
  · intro j
    change IsUnit (eval (f ∘ x) (MvPolynomial.map f (P.unitValue j)))
    rw [evaluate]
    exact (hx.2 j).map f.toMonoidHom

/-- The adjoined inverse entries are sent to the inverse entries of the
target chart. This requires no new choice at the target. -/
theorem inverse_coordinates (x : P.Point (R := R)) :
    (change f P).extendedPoint ⟨f ∘ x.val, point_map f P x.val x.property⟩ =
      f ∘ P.extendedPoint x := by
  let y : (change f P).Point (R := S) := ⟨_, point_map f P x.val x.property⟩
  have e : (fun j => ↑((y.property.2 j).unit⁻¹) : Fin P.unitCount → S) =
      fun j => f ↑((x.property.2 j).unit⁻¹) :=
    (change f P).inverse_variables_unique y.val _ _
      (fun j => (y.property.2 j).val_inv_mul)
      (fun j => (unit f x.val (P.unitValue j) _ (x.property.2 j).val_inv_mul).1)
  funext z
  cases z with
  | inl => rfl
  | inr j => exact congrFun e j

variable {U C W U' C' W' : Type*}

/-- Every value of the missing coordinates satisfying the actual
equations and unit conditions, for this input and parameter. -/
abbrev completions (coords : U → C → W → Fin P.coordinateCount → R) (x : U) (c : C) :=
  {w : W // P.PointCondition (coords x c w)}

/-- Section 20.3. A parameter passes when its completion space has a point. -/
def Valid (coords : U → C → W → Fin P.coordinateCount → R) (x : U) (c : C) : Prop :=
  Nonempty (completions P coords x c)

/-- The test is exactly the existence of a tuple passing the original
equations and unit requirements of the Chapter 8 chart. -/
theorem valid_iff (coords : U → C → W → Fin P.coordinateCount → R) (x : U) (c : C) :
    Valid P coords x c ↔ ∃ w, P.PointCondition (coords x c w) :=
  nonempty_subtype

variable (coords : U → C → W → Fin P.coordinateCount → R)
  (coords' : U' → C' → W' → Fin P.coordinateCount → S)
  {x : U} {c : C} {y : U'} {d : C'} (carry : W → W')
  (raw : ∀ w, coords' y d (carry w) = f ∘ coords x c w)

/-- Carry all completions by their raw assignments. -/
def mapCompletion (e : completions P coords x c) :
    completions (change f P) coords' y d :=
  ⟨carry e.val, by rw [raw]; exact point_map f P _ e.property⟩

/-- The returned witness is the actual image of the supplied one. -/
theorem mapCompletion_val (e : completions P coords x c) :
    (mapCompletion f P coords coords' carry raw e).val = carry e.val := rfl

include raw in
/-- Forward preservation of Section 20.3, for an arbitrary coefficient map. -/
theorem valid_map : Valid P coords x c → Valid (change f P) coords' y d :=
  Nonempty.map (mapCompletion f P coords coords' carry raw)

end SHIGURE.Query.CoefficientTests
