import Formal.SHIGURE.Part4.DeformationsObstructions.PatchSpan
import Formal.SHIGURE.Part4.DeformationsObstructions.PatchAway
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Covering the Fitting open by standard charts in Theorem 12.21(3) -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra Extension
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V : Type v} {n : ℕ} (F : Fin n → MvPolynomial V B)

open PrimeSpectrum

/-- The spectrum of the localization maps onto the distinguished open. -/
theorem image (c : Fin n ↪ V) :
    Set.range (comap (algebraMap (Base F) (Chart F (split c)))) =
      basicOpen (delta F (split c)) :=
  localization_away_comap_range _ _

variable [Fintype V]

/-- The open where the Fitting ideal does not vanish. -/
def locus (s : ℕ) : Set (PrimeSpectrum (Base F)) := (zeroLocus (ideal F s))ᶜ

/-- The Fitting condition is open. -/
theorem isOpen (s : ℕ) : IsOpen (locus F s) :=
  (isClosed_zeroLocus _).isOpen_compl

/-- Membership amounts to avoiding one of the chosen minors. -/
theorem mem_locus (s : ℕ) (h : Fintype.card V = n + s) (x : PrimeSpectrum (Base F)) :
    x ∈ locus F s ↔ ∃ c : Fin n ↪ V, delta F (split c) ∉ x.asIdeal := by
  rw [locus,Set.mem_compl_iff,mem_zeroLocus,SetLike.coe_subset_coe,
    span F s h,Ideal.span_le,Set.range_subset_iff,not_forall]
  rfl

/-- The chart spectra cover precisely the specified Fitting open. -/
theorem cover (s : ℕ) (h : Fintype.card V = n + s) :
    locus F s = ⋃ c : Fin n ↪ V,
      Set.range (comap (algebraMap (Base F) (Chart F (split c)))) := by
  ext x
  simp only [mem_locus F s h,Set.mem_iUnion,image,SetLike.mem_coe,mem_basicOpen]

end SHIGURE.SmoothPatch
