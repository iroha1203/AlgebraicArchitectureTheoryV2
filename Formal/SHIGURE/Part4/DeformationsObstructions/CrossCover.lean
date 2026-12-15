import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow

/-!
# Dimension shifting for Theorem 12.9

Implementation notes. The coefficient sequence uses the free cover from
Appendix C.3. Its kernel can serve as the next coefficient module, so the
same long exact sequence applies at each step without changing resolutions.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory

universe u
variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- The relations of the free cover of an arbitrary coefficient module in C.3. -/
def coverSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.kernelSequence (cover M)

/-- The cover is epic since every element of M has a generator. This gives the
short exact coefficient sequence used for dimension shifting in Theorem 12.9. -/
theorem coverSequence_exact : (coverSequence M).ShortExact where
  exact := ShortComplex.kernelSequence_exact (cover M)
  mono_f := inferInstanceAs (Mono (ShortComplex.kernelSequence (cover M)).f)
  epi_g := cover_epi M

/-- The middle term of `coverSequence` is free on the elements of M, so
`tor_flat` applies to it in every positive degree of (12.4). -/
theorem coverSequence_flat : Module.Flat R (coverSequence M).X₂ :=
  inferInstanceAs (Module.Flat R (M →₀ R))

end SHIGURE.DerivedTensor
