import Formal.SHIGURE.Part4.Ariadne.ScopeFour

/-! # Two-term complexes for linear changes in Construction 13.4

## Implementation notes

Use the same universe lifts as the relative complex. Keeping the
variables and equations in their own universes avoids any coding
of one index type into the other.
-/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne
namespace Two
variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

/-- Variables and equations followed by zero objects. -/
def terms (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] :
    ℕ → Ab.{max u v}
  | 0 => AddCommGrpCat.of (ULift.{max u v} A)
  | 1 => AddCommGrpCat.of (ULift.{max u v} B)
  | _ + 2 => AddCommGrpCat.of PUnit

/-- The first differential applies the specified equations. -/
def diff : ∀ i, terms A B i ⟶ terms A B (i+1)
  | 0 => AddCommGrpCat.ofHom (Four.raised.{max u v} f)
  | _ + 1 => 0

/-- All pairs of successive differentials compose to zero. -/
theorem sq (i : ℕ) : diff f i ≫ diff f (i+1) = 0 := by
  rw [show diff f (i+1) = 0 from rfl, Limits.comp_zero]

/-- The two-term cochain complex associated to a single homomorphism. -/
def bundle := CochainComplex.of (terms A B) (diff f) (sq f)

/-- The degree-zero differential realizes the original homomorphism. -/
theorem bundle_d : (bundle f).d 0 1 = diff f 0 :=
  CochainComplex.of_d _ _ _ 0

end Two

end SHIGURE.Exhaustion
