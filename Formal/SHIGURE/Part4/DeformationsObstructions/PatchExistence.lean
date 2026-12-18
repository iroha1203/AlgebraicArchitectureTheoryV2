import Formal.SHIGURE.Part4.DeformationsObstructions.PatchNilpotent
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchHensel

/-! # Unspecified free lifts in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V U : Type v} {n : ℕ}
  (F : Fin n → MvPolynomial V B) (e : (Fin n ⊕ U) ≃ V)
  {R : Type w} [CommRing R] [Algebra B R]

open SimpleRoot Ideal.Quotient IsLocalRing
variable {N : Ideal R} (f : Chart F e →ₐ[B] R ⧸ N)

/-- A choice of representatives supplies all free coordinates at once. -/
theorem representatives :
    ∃ t : U → R, mk N ∘ t = free e (values F e f) := by
  choose t ht using fun i => mk_surjective (free e (values F e f) i)
  exact ⟨t,funext ht⟩

/-- Every point lifts through a nilpotent ideal. -/
theorem exists_nilpotent (hN : IsNilpotent N) :
    ∃ g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f := by
  obtain ⟨t,ht⟩ := representatives F e f
  obtain ⟨g,hg,_⟩ := nilpotent F e f t ht hN
  exact ⟨g,hg.1⟩

variable [IsLocalRing R]

/-- Hensel lifting with no free lifts prescribed. -/
theorem exists_hensel (h : Hensel R) (hN : N ≤ maximalIdeal R) :
    ∃ g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f := by
  obtain ⟨t,ht⟩ := representatives F e f
  obtain ⟨g,hg,_⟩ := hensel F e f t ht h hN
  exact ⟨g,hg.1⟩

/-- Complete local lifting with no free lifts prescribed. -/
theorem exists_complete [IsAdicComplete (maximalIdeal R) R] (hN : N ≤ maximalIdeal R) :
    ∃ g : Chart F e →ₐ[B] R, (mkₐ B N).comp g = f := by
  obtain ⟨t,ht⟩ := representatives F e f
  obtain ⟨g,hg,_⟩ := complete F e f t ht hN
  exact ⟨g,hg.1⟩

end SHIGURE.SmoothPatch
