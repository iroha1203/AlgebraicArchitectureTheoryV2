import Formal.SHIGURE.Part4.DeformationsObstructions.PatchBaseChange
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Preimages of Fitting opens in Theorem 12.21(3) -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open Fitting
variable (B : Type u) (C : Type v) (A : Type w) (D : Type t)
  [CommRing B] [CommRing C] [CommRing A] [CommRing D]
  [Algebra B C] [Algebra B A] [Algebra B D] [Algebra A D] [Algebra C D]
  [IsScalarTower B A D] [IsScalarTower B C D] [Algebra.IsPushout B C A D]
  [Module.FinitePresentation A (KaehlerDifferential B A)]

open PrimeSpectrum

/-- A prime contains the extended ideal precisely when its inverse image
contains the original one. -/
theorem preimage (I : Ideal A) :
    comap (algebraMap A D) ⁻¹' (zeroLocus I)ᶜ =
      (zeroLocus (Ideal.map (algebraMap A D) I))ᶜ := by
  ext p
  simp only [Set.mem_preimage,Set.mem_compl_iff,mem_zeroLocus,SetLike.coe_subset_coe,
    Ideal.map_le_iff_le_comap]
  rfl

/-- Base change for the open defined by the relative differentials. -/
theorem open_change (s : ℕ) :
    letI := after B C A D
    comap (algebraMap A D) ⁻¹' (zeroLocus (fittingIdeal A (KaehlerDifferential B A) s))ᶜ =
      (zeroLocus (fittingIdeal D (KaehlerDifferential C D) s))ᶜ := by
  letI := after B C A D
  rw [base_change B C A D,preimage]

end SHIGURE.SmoothPatch
