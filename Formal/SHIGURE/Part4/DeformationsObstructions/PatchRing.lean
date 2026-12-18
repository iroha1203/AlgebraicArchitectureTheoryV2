import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The ring before localization in Theorem 12.21

## Implementation notes

We keep the same variable type across all charts and choose the
columns separately. Passing directly to the localized ring would
lose the unlocalized Jacobian used to compute the Fitting ideal.
-/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

/-- The ideal of all equations before selecting a minor. -/
def relations : Ideal (MvPolynomial V B) := Ideal.span (Set.range F)

/-- The algebra A₀ of Theorem 12.21(3). -/
abbrev Base (F : Fin n → MvPolynomial V B) := MvPolynomial V B ⧸ relations F

/-- The unlocalized coordinates. -/
def coords (i : V) : Base F := Ideal.Quotient.mk (relations F) (X i)

/-- Applying a point to a polynomial class is ordinary evaluation. -/
theorem read (g : Base F →ₐ[B] R) (p : MvPolynomial V B) :
    g (Ideal.Quotient.mk (relations F) p) = aeval (g ∘ coords F) p := by
  have eq : g.comp (Ideal.Quotient.mkₐ B (relations F)) = aeval (g ∘ coords F) :=
    MvPolynomial.algHom_ext fun i => (aeval_X (R := B) (g ∘ coords F) i).symm
  exact DFunLike.congr_fun eq p

/-- Every point solves every equation. -/
theorem solves (g : Base F →ₐ[B] R) (i : Fin n) :
    aeval (g ∘ coords F) (F i) = 0 := by
  rw [← read,Ideal.Quotient.eq_zero_iff_mem.mpr
    (show F i ∈ relations F from Ideal.subset_span (Set.mem_range_self i)),map_zero]

/-- The map induced by a simultaneous solution. -/
def descend (x : V → R) (h : ∀ i, aeval x (F i) = 0) : Base F →ₐ[B] R :=
  Ideal.Quotient.liftₐ _ (aeval x) (by
    suffices he : relations F ≤ RingHom.ker (aeval (R := B) x) from fun _ hx => he hx
    exact Ideal.span_le.mpr (Set.range_subset_iff.mpr h))

/-- Recover the given values. -/
theorem descend_apply (x : V → R) (h : ∀ i, aeval x (F i) = 0) (i : V) :
    descend F x h (coords F i) = x i := aeval_X x i

/-- Coordinates determine an algebra map. -/
theorem base_ext {f g : Base F →ₐ[B] R} (h : f ∘ coords F = g ∘ coords F) : f = g := by
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [read,read,h]

end SHIGURE.SmoothPatch
