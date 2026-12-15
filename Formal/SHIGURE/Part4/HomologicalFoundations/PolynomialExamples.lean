import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialResolution

/-!
# The variable indexed by zero in the resolution of the integers

Over the integers, naming zero gives a nonzero polynomial. Its class
nevertheless vanishes in degree zero of the normalized complex.
-/

namespace SHIGURE.PolynomialResolution
open CategoryTheory Simplicial Opposite

/-- The zero-indexed variable gives a nonzero element of the augmentation
kernel and is the zeroth face of a normalized one-simplex. -/
theorem integer_zero_name_lift :
    let A := CommAlgCat.of ℤ ℤ
    let X := modules A
    let x : X.left _⦋0⦌ := name A 0 0
    x ≠ 0 ∧ (X.hom.app (op ⦋0⦌)).hom x = 0 ∧
      ∃ y : X.left _⦋1⦌, (X.left.δ (0 : Fin 2)).hom y = x ∧
        (X.left.δ (1 : Fin 2)).hom y = 0 := by
  intro A X x
  have h : (X.hom.app (op ⦋0⦌)).hom x = 0 := by
    change pull A (empty 1) (name A 0 0) = 0
    rw [augmentation_eval, evaluate_name]
  exact ⟨name_zero_ne A 0, h, (augmentation_eq_zero_iff X (extra A) x).mp h⟩

end SHIGURE.PolynomialResolution
