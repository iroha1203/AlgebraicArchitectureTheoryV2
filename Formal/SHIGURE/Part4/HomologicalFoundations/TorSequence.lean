import Formal.SHIGURE.Part4.HomologicalFoundations.TorModel
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Tensoring a resolution with a coefficient sequence (Appendix C.3)

Implementation notes. Use a fixed projective resolution in the first
variable. Its terms are flat, so a short exact coefficient sequence remains
short exact degreewise. This supplies the connecting maps used in C.10.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory MonoidalCategory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] {X : ModuleCat.{u} R}
  (P : ProjectiveResolution X)
  {S T : ShortComplex (ModuleCat.{u} R)}

/-- Apply the chain model of C.3 to a coefficient sequence. -/
def sequence (S : ShortComplex (ModuleCat.{u} R)) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (modelMap P S.f) (modelMap P S.g)
    (by rw [← modelMap_comp, S.zero, modelMap_zero])

/-- C.3, flatness of each resolution term preserves short exactness. -/
theorem sequence_exact (h : S.ShortExact) : (sequence P S).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  haveI : Module.Projective R (P.complex.X i) := inferInstance
  have := h.mono_f
  have := h.epi_g
  exact h.map (tensorLeft (P.complex.X i))

/-- A commuting map of coefficients yields a commuting map of sequences. -/
def sequenceMap (f : S ⟶ T) : sequence P S ⟶ sequence P T where
  τ₁ := modelMap P f.τ₁
  τ₂ := modelMap P f.τ₂
  τ₃ := modelMap P f.τ₃
  comm₁₂ := by
    change modelMap P f.τ₁ ≫ modelMap P T.f = modelMap P S.f ≫ modelMap P f.τ₂
    rw [← modelMap_comp, ← modelMap_comp, f.comm₁₂]
  comm₂₃ := by
    change modelMap P f.τ₂ ≫ modelMap P T.g = modelMap P S.g ≫ modelMap P f.τ₃
    rw [← modelMap_comp, ← modelMap_comp, f.comm₂₃]

/-- C.3, the boundary on the homology of the tensor complexes. -/
def boundary (h : S.ShortExact) (n : ℕ) :
    (model P S.X₃).homology (n+1) ⟶ (model P S.X₁).homology n :=
  (sequence_exact P h).δ (n+1) n (by simp)

/-- The boundary commutes with maps of short exact coefficient sequences. -/
theorem boundary_natural (f : S ⟶ T) (h : S.ShortExact) (h' : T.ShortExact) (n : ℕ) :
    boundary P h n ≫ homologyMap (modelMap P f.τ₁) n =
      homologyMap (modelMap P f.τ₃) (n+1) ≫ boundary P h' n :=
  HomologySequence.δ_naturality (sequenceMap P f) (sequence_exact P h)
    (sequence_exact P h') (n+1) n (by simp)

/-- C.3, flatness of the coefficient module kills all positive Tor. -/
theorem tor_flat (X M : ModuleCat.{u} R) [Module.Flat R M] (n : ℕ) :
    Limits.IsZero (tor X M (n+1)) := by
  apply Limits.IsZero.of_iso _ (torIso (resolution X) M (n+1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rw [HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  exact Module.Flat.rTensor_shortComplex_exact M _ ((resolution X).exact_succ n)

end SHIGURE.DerivedTensor
