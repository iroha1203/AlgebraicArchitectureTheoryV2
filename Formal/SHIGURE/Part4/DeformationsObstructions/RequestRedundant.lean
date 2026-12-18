import Formal.SHIGURE.Part4.DeformationsObstructions.RequestSpecified
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestLiftTest

/-! # Repeated equations and specified classes in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial
namespace Test
variable (k : Type) [CommRing k]

/-- Two identical equations in the same prescribed coordinate. -/
def twice (_ : Bool) : MvPolynomial (Unit ⊕ Unit) k := fixed k ()

/-- The origin solves the repeated system. -/
theorem solution : Solves (twice k) 0 0 := fun _ => at_zero k ()

/-- A repeated relation forces two equal components of every
functional. The ambient equation columns have no such restriction. -/
theorem not_onto [Nontrivial k] :
    letI := (aeval (R := k) (0 : Unit → k)).toAlgebra
    letI := (scalar (twice k) 0 0 (solution k)).toAlgebra
    ¬ Function.Surjective (evaluate (twice k)) := by
  letI := (aeval (R := k) (0 : Unit → k)).toAlgebra
  letI := (scalar (twice k) 0 0 (solution k)).toAlgebra
  intro s
  obtain ⟨f,h⟩ := s (fun i => if i then (1 : k) else 0)
  have e : evaluate (twice k) f false = evaluate (twice k) f true := rfl
  rw [h] at e
  exact zero_ne_one e

/-- Redundant equations give a strict inclusion even after quotienting
by the image of the internal derivative. -/
theorem strict [Nontrivial k] :
    letI := (aeval (R := k) (0 : Unit → k)).toAlgebra
    letI := (scalar (twice k) 0 0 (solution k)).toAlgebra
    ¬ Function.Surjective (embed (twice k) 0 0 (solution k)) := by
  exact fun s => not_onto k ((embed_surjective_iff _ _ _ (solution k)).mp s)

/-- Apply the actual comparison on Ext twice to the fixed equation.
The unchanged demand maps to zero and the unit demand does not. -/
theorem compared [Nontrivial k] :
    obstruction (fixed k) 0 0 0 = 0 ∧ obstruction (fixed k) 0 0 1 ≠ 0 := by
  letI := (aeval (R := k) (0 : Unit → k)).toAlgebra
  letI := (scalar (fixed k) 0 0 (at_zero k)).toAlgebra
  constructor
  · letI := (demand (0 : Unit → k) 0).toAlgebra
    rw [← injection_specified _ _ _ _ (at_zero k), vanishes, map_zero]
  · letI := (demand (0 : Unit → k) 1).toAlgebra
    rw [← injection_specified _ _ _ _ (at_zero k)]
    intro e
    apply contrast k
    apply faithful _ _ _ 1 (at_zero k)
    rw [map_zero]
    exact e

end Test

end SHIGURE.Request
