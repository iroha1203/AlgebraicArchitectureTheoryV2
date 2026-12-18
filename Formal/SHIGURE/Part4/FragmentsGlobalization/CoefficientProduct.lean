import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientData

/-! # Products of the coefficient maps in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

variable {A B : Type} [CommRing A] [CommRing B]

/-- Apply a coefficient map simultaneously in all positions. -/
def each (f : A →+ B) : (ℕ → A) →+ (ℕ → B) where
  toFun x n := f (x n)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_zero' := funext fun _ => map_zero _

/-- The difference operator commutes with every additive map. -/
theorem comm (f : A →+ B) (x : ℕ → A) :
    diff B (each f x) = each f (diff A x) := by
  funext n
  change f (x n) - 2 * f (x (n+1)) = f (x n - 2 * x (n+1))
  rw [two_mul,two_mul,map_sub,map_add]

/-- Products preserve the kernel and the image in this coefficient sequence. -/
theorem exact_product : Function.Exact (each diagonal) (each gap) := by
  intro x
  constructor
  · intro h
    choose m hm using fun n => (exact_pair (x n)).mp (congrFun h n)
    exact ⟨m,funext hm⟩
  · rintro ⟨m,rfl⟩
    exact funext fun n => exact_pair.apply_apply_eq_zero (m n)

/-- Integer sequences still embed. -/
theorem each_mono : Function.Injective (each diagonal) :=
  fun _ _ h => funext fun i => diagonal_mono (congrFun h i)

/-- Every sequence on the overlap admits a simultaneous lift. -/
theorem each_onto : Function.Surjective (each gap) := by
  intro z
  choose x h using fun n => gap_onto (z n)
  exact ⟨x,funext h⟩

end SHIGURE.Coefficient
