import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Free polynomial stages of the resolution (Appendices C.1 and C.3)

Implementation notes. Stage zero is the augmented algebra. At each step
take the polynomial algebra on the entire underlying set of the preceding
stage. A name is the variable indexed by an element, without imposing any
additive or multiplicative relations between the indices.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open MvPolynomial
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The augmentation followed by the iterates of the free algebra construction. -/
def stage : ℕ → CommAlgCat.{u} k
  | 0 => A
  | n+1 => CommAlgCat.of k (MvPolynomial (stage n) k)

/-- The extra degeneracy of the underlying sets sends an element to its name. -/
def name (n : ℕ) (x : stage A n) : stage A (n+1) := X x

/-- Evaluate the outermost polynomial. -/
def evaluate (n : ℕ) : stage A (n+1) →ₐ[k] stage A n := aeval id

/-- Evaluation is split on underlying sets. -/
theorem evaluate_name (n : ℕ) (x : stage A n) : evaluate A n (name A n x) = x :=
  aeval_X _ _

/-- Unlike the polynomial evaluation, the splitting itself need not be additive. -/
theorem name_zero_ne [Nontrivial k] (n : ℕ) : name A n 0 ≠ 0 :=
  X_ne_zero _

/-- Inserting consecutive names corresponds to repeating a vertex. -/
def names {i j : ℕ} (h : i ≤ j) : stage A i → stage A j :=
  Nat.leRecOn (C := fun r => stage A r) h (fun {_} y => name A _ y)

/-- Inserting no names leaves an element unchanged. -/
theorem names_refl {i : ℕ} (x : stage A i) : names A (le_refl i) x = x := by
  exact Nat.leRecOn_self (C := fun r => stage A r) (next := fun {_} y => name A _ y) x

/-- Inserting one further name. -/
theorem names_succ {i j : ℕ} (h : i ≤ j) (x : stage A i) :
    names A (Nat.le.step h) x = name A j (names A h x) := by
  exact Nat.leRecOn_succ (C := fun r => stage A r) h (next := fun {_} y => name A _ y) x

end SHIGURE.PolynomialResolution
