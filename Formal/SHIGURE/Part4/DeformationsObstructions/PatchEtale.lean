import Formal.SHIGURE.Part4.DeformationsObstructions.PatchExistence

/-! # The standard étale case of Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

open SimpleRoot Ideal.Quotient IsLocalRing
variable [IsEmpty U] {N : Ideal R} (f : Chart F e →ₐ[B] R ⧸ N)

/-- When there are no free coordinates, the nilpotent lifting
property gives uniqueness of the map itself. -/
theorem etale (hN : IsNilpotent N) :
    ∃! g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f := by
  obtain ⟨t,ht⟩ := representatives F e f
  obtain ⟨g,hg,h⟩ := nilpotent F e f t ht hN
  exact ⟨g,hg.1,fun d hd => h d ⟨hd,Subsingleton.elim _ _⟩⟩

variable [IsLocalRing R]

/-- Unique lifting also holds in the étale case for a Hensel ring. -/
theorem etale_hensel (h : Hensel R) (hN : N ≤ maximalIdeal R) :
    ∃! g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f := by
  obtain ⟨t,ht⟩ := representatives F e f
  obtain ⟨g,hg,u⟩ := hensel F e f t ht h hN
  exact ⟨g,hg.1,fun d hd => u d ⟨hd,Subsingleton.elim _ _⟩⟩

/-- The étale specialization for complete local rings. -/
theorem etale_complete [IsAdicComplete (maximalIdeal R) R] (hN : N ≤ maximalIdeal R) :
    ∃! g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f :=
  etale_hensel F e f (hensel_of_bijective (AdicCompletion.of_bijective (maximalIdeal R) R)) hN

end SHIGURE.SmoothPatch
