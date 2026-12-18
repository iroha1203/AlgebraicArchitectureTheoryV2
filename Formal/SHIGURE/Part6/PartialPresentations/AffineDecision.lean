import Formal.SHIGURE.Part6.PartialPresentations.AffineValue
import Formal.SHIGURE.Part6.PartialPresentations.FieldDirections

/-! # Deciding affine equations on a presentation (Proposition 18.9)

## Implementation notes

The check of Theorem 18.3 supplies the base point for the finite test of
Proposition 18.9. Requiring a point from the caller would leave consistency
to be decided separately for each subfamily of Proposition 19.12. Following
Definition 18.4, a failed check returns `none`, reserving `some .no` for
refutation on a nonempty family.

The integral calculation retains the direction generators of Lemma 21.24.
Over a field their images in primitive coordinates can be dependent, so
`fieldValue` uses the basis computed by `Smith.System.fieldDirections`.
-/

namespace SHIGURE.Observation.Affine

open Smith Matrix
universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {P : Presentation F} {m n k q : ℕ}

/-- Use the point of Theorem 18.3 only on success, keeping inconsistency
separate from the three outcomes of Proposition 18.9. -/
private def valueFromCheck {E : Type w} (c : Check P E) (f : ↥P.Comp → Truth) : Option Truth :=
  match c with
  | .failed _ _ => none
  | .found x => some (f x)

section Generators

variable {R : Type v} [CommRing R] [IsDomain R] [DecidableEq R]
  {S : Smith.System R m n k} (a : Affine P S) (D : Strategy R)
  (B : Mat R q n) (e : Fin q → R)

/-- Evaluate the equations of Proposition 18.9 with the same elimination
strategy for completion and for the residual system. -/
def testValue : Option Truth :=
  valueFromCheck (a.test D) fun w => affineTruth D (a.coord w.val) (S.directions D) B e

/-- Correctness of `testValue` for Proposition 18.9, including the empty
fiber detected by the check of Theorem 18.3. -/
theorem value_eq_testValue :
    value P.Comp (fun y => B *ᵥ a.coord y = e) = a.testValue D B e := by
  unfold testValue
  cases a.test D with
  | failed _ h => exact (value_none _ _).mpr h
  | found w => exact a.value_eq_affineTruth D w.property B e

end Generators

section Integers

variable {S : Smith.System ℤ m n k} (a : Affine P S) (B : Mat ℤ q n) (e : Fin q → ℤ)

/-- Proposition 18.9 over the integers. Use the completion and direction
lattice obtained by integer elimination in Lemma 21.24. -/
def integerValue : Option Truth :=
  valueFromCheck a.integerTest fun w =>
    affineTruth integerStrategy (a.coord w.val) (S.directions integerStrategy) B e

/-- Proposition 18.9 over the integers, starting with the finite affine
presentation of Theorem 18.3 and the equations to be tested. -/
theorem value_eq_integerValue :
    value P.Comp (fun y => B *ᵥ a.coord y = e) = a.integerValue B e :=
  a.value_eq_testValue integerStrategy B e

end Integers

section Fields

variable {K : Type v} [Field K] [DecidableEq K] {S : Smith.System K m n k} (a : Affine P S)

/-- Proposition 18.9 over an effective field. Apply the basis test only
after successful elimination of the completion constraints in (18.1). -/
def fieldValue (B : Mat K q n) (e : Fin q → K) : Option Truth :=
  valueFromCheck a.fieldTest fun w =>
    affineTruth (fieldStrategy K) (a.coord w.val) S.fieldDirections B e

/-- The nonempty branch of `fieldValue` at any completion, exposing the
basis matrix for the three tests of Proposition 18.9. -/
theorem value_eq_fieldAffineTruth {w} (hw : w ∈ P.Comp) (B : Mat K q n) (e : Fin q → K) :
    value P.Comp (fun y => B *ᵥ a.coord y = e) =
      some (affineTruth (fieldStrategy K) (a.coord w) S.fieldDirections B e) :=
  Observation.value_eq_affineTruth (fieldStrategy K) _ _ B e a.coord (a.all_field_coordinates hw)

/-- Proposition 18.9 over a field with effective operations and equality.
The check of Theorem 18.3 handles consistency and constructs the point. -/
theorem value_eq_fieldValue (B : Mat K q n) (e : Fin q → K) :
    value P.Comp (fun y => B *ᵥ a.coord y = e) = a.fieldValue B e := by
  unfold fieldValue
  cases a.fieldTest with
  | failed _ h => exact (value_none _ _).mpr h
  | found w => exact a.value_eq_fieldAffineTruth w.property B e

end Fields
end SHIGURE.Observation.Affine
