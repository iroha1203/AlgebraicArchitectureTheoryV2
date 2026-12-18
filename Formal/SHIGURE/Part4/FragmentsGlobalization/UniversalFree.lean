import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicFree
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonChange

/-! # The signed free complex in Proposition 13.7

## Implementation notes

The conormal differential for the chosen relations is minus the map
in the dyadic resolution. Keep that sign on both copies of the free
module, over the universal ring and after specialization. Replacing it
by the positive differential without an explicit change of basis would
leave the sign of the obstruction undetermined. Starting with a chain
complex lets us reuse the grading change of Appendix C.1.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Algebra CategoryTheory CategoryTheory.Limits Dyadic
variable (R : Type u) [CommRing R]

/-- The two free modules and zero elsewhere, before changing the grading. -/
def term : ℕ → ModuleCat.{u} R
  | 0 | 1 => ModuleCat.of R (F R)
  | _+2 => ModuleCat.of R PUnit.{u+1}

/-- Minus the relation map in the localization resolution. -/
def arrow : ∀ i, term R (i+1) ⟶ term R i
  | 0 => ModuleCat.ofHom (-b R)
  | _+1 => 0

/-- Every adjacent pair contains a zero differential. -/
theorem consecutive_zero (i : ℕ) : arrow R (i+1) ≫ arrow R i = 0 := by
  rw [arrow,zero_comp]

/-- The free chain model over either A or the integers. -/
def chain := ChainComplex.of (term R) (arrow R) (consecutive_zero R)

/-- Read the actual nontrivial differential. -/
theorem chain_d : (chain R).d 1 0 = ModuleCat.ofHom (-b R) :=
  ChainComplex.of_d _ _ _ 0

/-- Place the relation term at minus one and the changes at zero. -/
abbrev K := (chain R).extend ComplexShape.embeddingDownNat

end SHIGURE.Universal
