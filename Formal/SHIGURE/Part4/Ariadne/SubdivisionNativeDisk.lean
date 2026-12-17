import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.HomologicalComplex

/-! # The extra two degrees of Theorem 11.12

## Implementation notes

Use the same successive-map constructor as in `Four.bundle`. Unlike
`HomologicalComplex.double` on arbitrary indices this computes to the
chosen group in the first two degrees and to the trivial group elsewhere
without transports along index equalities.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Split
open CategoryTheory CategoryTheory.Limits
universe a

variable (A : Type a) [AddCommGroup A]

/-- Terms of the identity complex concentrated in degrees zero and one. -/
def term : ℕ → Ab.{a}
  | 0 | 1 => AddCommGrpCat.of A
  | _ + 2 => AddCommGrpCat.of PUnit

/-- The only possibly nonzero differential is the identity. -/
def arrow : ∀ i, term A i ⟶ term A (i+1)
  | 0 => 𝟙 _
  | _ + 1 => 0

/-- The extra summand in the relative splitting. -/
def disk : CochainComplex Ab.{a} ℕ :=
  CochainComplex.of (term A) (arrow A) fun i =>
    show arrow A i ≫ (0 : term A (i+1) ⟶ term A (i+1+1)) = 0 from comp_zero

/-- Read the differential without unfolding the shape test. -/
theorem disk_d (i : ℕ) : (disk A).d i (i+1) = arrow A i :=
  CochainComplex.of_d _ _ _ _

end SHIGURE.Ariadne.Subdivision.Split
