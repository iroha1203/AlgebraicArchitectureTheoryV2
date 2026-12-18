import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation

/-! # Square-zero parameters in Setting 12.15

## Implementation notes

Each extra dual number records the coefficients without and with the
last parameter. This retains products of distinct parameters even in
characteristic two. Killing the square of the full augmentation ideal
at the outset would discard exactly the coefficients being measured.
 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]

/-- The two-parameter algebra in the order i, j. -/
def Pair := DualNumber (DualNumber k)

/-- The three-parameter algebra in the order 1, 2, 3. -/
def Triple := DualNumber (Pair k)

/-- Cache the inherited ring structure before adjoining a third variable. -/
instance pairRing : CommRing (Pair k) :=
  inferInstanceAs (CommRing (DualNumber (DualNumber k)))

/-- The ring laws for three parameters are inherited from dual numbers. -/
instance tripleRing : CommRing (Triple k) :=
  inferInstanceAs (CommRing (DualNumber (Pair k)))

/-- The two distinguished parameters as elements of the iterated algebra. -/
def two : Fin 2 → Pair k := (![inl ε,ε] : Fin 2 → DualNumber (DualNumber k))

/-- The three distinguished parameters. -/
def three : Fin 3 → Triple k :=
  (![inl (two k 0),inl (two k 1),ε] : Fin 3 → DualNumber (Pair k))

/-- Adjoining another variable preserves a square-zero element. -/
theorem inl_square {A : Type v} [CommRing A] (x : A) (h : x * x = 0) :
    (inl x : DualNumber A) * inl x = 0 := by
  rw [← inl_mul,h,inl_zero]

/-- Both of the two parameters are square-zero. -/
theorem two_square (i : Fin 2) : two k i * two k i = 0 := by
  revert i
  exact Fin.forall_fin_two.mpr ⟨inl_square _ DualNumber.eps_mul_eps,DualNumber.eps_mul_eps⟩

/-- Each of the three parameters is square-zero. -/
theorem three_square (i : Fin 3) : three k i * three k i = 0 := by
  have h := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i
  rcases h with rfl|rfl|rfl
  · exact inl_square _ (two_square k 0)
  · exact inl_square _ (two_square k 1)
  · exact DualNumber.eps_mul_eps

end SHIGURE.Mixed
