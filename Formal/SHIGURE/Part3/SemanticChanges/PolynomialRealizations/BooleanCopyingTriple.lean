import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CopyingTriplesWithoutPrimitives
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BooleanProductPoints
import Formal.SHIGURE.Part2.CopyingCoalgebra
import Mathlib.Tactic.Abel

/-! # The original Boolean-product copying triple

The two endpoints are independent constant realizations of the same one-sort
presentation without primitive operations or Laws. The arrow is constructed
from the original two-coefficient copying rows. It is retained as an actual
relative sheaf map, a primitive mixed change, and its original comma object.

## Implementation notes

The common sort is universe polymorphic. Lifted natural and Boolean labels
are identified with the literal original labels by the equivalences in the
product-point module. Empty primitive families generate all preservation
proofs; the raw arrow is not assumed to come from a native constant function.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.BooleanCopying

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Copying

/-- The original affine coefficient scheme, at the universe of the native comparators. -/
abbrev BooleanBase : Scheme.{u} := Spec (CommRingCat.of BooleanProductRing.{u})

/-- The original row has coefficients e_n at true and one minus e_n at false. -/
def booleanRow (n : ULift.{u} ℕ) : CopyCoalgebra BooleanProductRing.{u} (ULift.{u} Bool) :=
  Finsupp.single (ULift.up true) (coordinateIdempotent BooleanField n.down) +
    Finsupp.single (ULift.up false) (1 - coordinateIdempotent BooleanField n.down)

/-- The true coefficient is the original named coordinate idempotent. -/
@[simp] theorem booleanRow_true (n : ULift.{u} ℕ) :
    booleanRow n (ULift.up true) = coordinateIdempotent BooleanField n.down := by
  simp [booleanRow]

/-- The false coefficient is the original complementary idempotent. -/
@[simp] theorem booleanRow_false (n : ULift.{u} ℕ) :
    booleanRow n (ULift.up false) = 1 - coordinateIdempotent BooleanField n.down := by
  simp [booleanRow]

/-- The original two coefficients satisfy every copying row equation of Theorem 4.3. -/
theorem booleanRow_isCopyRow (n : ULift.{u} ℕ) : IsCopyRow (booleanRow n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b⟩
    cases b
    · rw [booleanRow_false]
      change (1 - coordinateIdempotent BooleanField n.down) *
        (1 - coordinateIdempotent BooleanField n.down) = 1 - coordinateIdempotent BooleanField n.down
      ext m
      by_cases h : m = n.down
      · subst m; simp
      · simp [coordinateIdempotent_ne BooleanField n.down m h]
    · rw [booleanRow_true]
      exact coordinateIdempotent_idempotent BooleanField n.down
  · rintro ⟨b⟩ ⟨c⟩ hbc
    cases b <;> cases c
    · exact False.elim (hbc rfl)
    · ext m
      by_cases h : m = n.down
      · subst m; simp
      · simp [coordinateIdempotent_ne BooleanField n.down m h]
    · ext m
      by_cases h : m = n.down
      · subst m; simp
      · simp [coordinateIdempotent_ne BooleanField n.down m h]
    · exact False.elim (hbc rfl)
  · rw [booleanRow, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    rw [Finsupp.sum_single_index (by rfl), Finsupp.sum_single_index (by rfl)]
    abel

/-- The countably infinite input family consists of the actual original finite-support copying rows. -/
def booleanProductRows : CopyRows BooleanProductRing.{u} (ULift.{u} ℕ) (ULift.{u} Bool) :=
  ⟨booleanRow, booleanRow_isCopyRow⟩

/-- Theorem 4.3 generates the actual relative scheme map from the original coefficient rows. -/
def booleanProductSchemeMap :
    CopyScheme BooleanProductRing.{u} (ULift.{u} ℕ) ⟶
      CopyScheme BooleanProductRing.{u} (ULift.{u} Bool) :=
  (schemeRowsEquiv _ _).symm booleanProductRows

/-- The generated scheme arrow recovers all original rows as whole coefficient data. -/
theorem booleanProductSchemeMap_coefficients :
    schemeRowsEquiv (ULift.{u} ℕ) (ULift.{u} Bool) booleanProductSchemeMap = booleanProductRows :=
  (schemeRowsEquiv _ _).apply_symm_apply booleanProductRows

/-- The original actual copying sheaf map, constructed from that same scheme arrow. -/
def booleanProductSheafMap :
    constantCarrier BooleanBase.{u} (ULift.{u} ℕ) ⟶
      constantCarrier BooleanBase.{u} (ULift.{u} Bool) :=
  constantSchemeSheafMap booleanProductSchemeMap

/-- The original mixed interpretation is a native copying PrimitiveChange with the independently split endpoints. -/
def booleanProductTriple :
    CopyingTheory.PrimitiveChange (B₀ := BooleanBase.{u}) (Interpretation.identity noOpsTheory) :=
  noOpsTriple booleanProductSheafMap

/-- Its actual comma Hom retains the complete original row-generated sheaf map. -/
theorem booleanProductTriple_comma_onSort (s : noOpsSignature.{u}.SortType) :
    (show constantCarrier BooleanBase.{u} (ULift.{u} ℕ) ⟶
        constantCarrier BooleanBase.{u} (ULift.{u} Bool) from
      booleanProductTriple.{u}.toComma.hom.hom.onSort s) = booleanProductSheafMap :=
  noOpsTriple_comma_onSort booleanProductSheafMap s

/-- Actual residue evaluation chooses true precisely on the basic open of the original coordinate idempotent. -/
theorem booleanProductSheafMap_true_iff (p : PrimeSpectrum BooleanProductRing.{u}) (n : ULift.{u} ℕ) :
    residueValue booleanProductSheafMap p n = ULift.up true ↔
      coordinateIdempotent BooleanField n.down ∉ p.asIdeal := by
  change residueValue (constantSchemeSheafMap booleanProductSchemeMap) p n = _ ↔ _
  rw [residueValue_constantSchemeSheafMap]
  have h := mem_basicOpen_schemeRows booleanProductSchemeMap n (ULift.up true) p
  rw [booleanProductSchemeMap_coefficients] at h
  change p ∈ PrimeSpectrum.basicOpen (booleanRow n (ULift.up true)) ↔ _ at h
  rw [booleanRow_true, PrimeSpectrum.mem_basicOpen] at h
  exact h.symm

end SHIGURE.SemanticChanges.BooleanCopying
