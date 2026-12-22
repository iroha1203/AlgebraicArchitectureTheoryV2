import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialTransport
import Mathlib.Data.ZMod.Basic

/-! # Testing a nontrivial change of polynomial coordinates

## Implementation notes

A cyclic permutation and its inverse differ in three variables.
One coefficient dies under projection and a surviving constant singles
out one output. We can therefore detect a reversal of either coordinate
map, including reversal of both at once.
-/

namespace SHIGURE.Reconstruction.Polynomial.Witnesses

open MvPolynomial

noncomputable section

/-- Three source polynomials with a marked constant and an extra cross term. -/
def cyclicSource : Graph (ℤ × ℤ) (ZMod 3) (ZMod 3) :=
  Graph.readPolynomial fun j =>
    X j + (if j = 0 then 1 else 0) + C ((0, 1) : ℤ × ℤ) * X (j + 1)

/-- At the target the marked output has moved on by one place. -/
def cyclicTarget : Graph ℤ (ZMod 3) (ZMod 3) :=
  Graph.readPolynomial fun j => X j + (if j = 1 then 1 else 0)

/-- Rotation on the three coordinates. -/
def cycle : ZMod 3 ≃ ZMod 3 := Equiv.addRight 1

/-- All algebras accept the simultaneous rotation and projection. -/
theorem cyclic_transport :
    cyclicSource.Transports cyclicTarget (RingHom.fst ℤ ℤ) cycle cycle := by
  rw [Graph.transports_iff_polynomial]
  intro j
  simp [cyclicSource, cyclicTarget, Graph.polynomial_readPolynomial, cycle, apply_ite]

/-- The output with the distinguished constant detects reversal of the output map. -/
theorem cyclic_output (e : ZMod 3 ≃ ZMod 3) :
    ¬cyclicSource.Transports cyclicTarget (RingHom.fst ℤ ℤ) e cycle.symm := by
  rw [Graph.transports_iff_polynomial]
  intro h
  have b := congrArg (constantCoeff (σ := ZMod 3) (R := ℤ)) (h 0)
  have bad : cycle.symm 0 ≠ 1 := by decide
  simp [cyclicSource, cyclicTarget, Graph.polynomial_readPolynomial, bad] at b

/-- The surviving variable detects reversal of the input map alone. -/
theorem cyclic_input :
    ¬cyclicSource.Transports cyclicTarget (RingHom.fst ℤ ℤ) cycle.symm cycle := by
  rw [Graph.transports_iff_polynomial]
  intro h
  have b := h 0
  have good : cycle 0 = 1 := by decide
  have bad : cycle.symm 0 ≠ cycle 0 := by decide
  simp [cyclicSource, cyclicTarget, Graph.polynomial_readPolynomial, good] at b
  exact bad (b.trans good.symm)

end

end SHIGURE.Reconstruction.Polynomial.Witnesses
