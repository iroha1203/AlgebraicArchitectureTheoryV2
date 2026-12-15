import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatBoundary
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorSecond
import Formal.SHIGURE.Part4.HomologicalFoundations.TorExact

/-!
# Flat base change of the coefficient sequence (Theorem 12.9)

The comparison in the second variable supplies a morphism from the
extended short exact sequence to the sequence on the extended resolution.
-/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory HomologicalComplex
universe u

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] {X : ModuleCat.{u} R} (P : ProjectiveResolution X)
  {T : ShortComplex (ModuleCat.{u} R)} (h : T.ShortExact)

include h in
/-- Flatness extends the original short exact sequence of coefficients. -/
theorem extendExact : (T.map (extend R S)).ShortExact := by
  letI := finiteLimits (R := R) S
  letI := Functor.additive_of_preserves_binary_products (extend R S)
  haveI := h.mono_f
  haveI := h.epi_g
  exact h.map (extend R S)

/-- Compare the two orders of extension and tensoring with a resolution. -/
def sequenceHom (T : ShortComplex (ModuleCat.{u} R)) :
    (sequence P T).map ((extend R S).mapHomologicalComplex _) ⟶
      sequence (resolved S P) (T.map (extend R S)) where
  τ₁ := (complexIso S P T.X₁).hom
  τ₂ := (complexIso S P T.X₂).hom
  τ₃ := (complexIso S P T.X₃).hom
  comm₁₂ := (complexIso_second S P T.f).symm
  comm₂₃ := (complexIso_second S P T.g).symm

/-- The Tor isomorphisms commute with the two connecting maps in every degree. -/
theorem torChange_delta (n : ℕ) :
    (extend R S).map (delta P h n) ≫ (torChange S P T.X₁ n).hom =
      (torChange S P T.X₃ (n+1)).hom ≫ delta (resolved S P) (extendExact S h) n := by
  letI := finiteLimits (R := R) S
  letI := Functor.additive_of_preserves_binary_products (extend R S)
  have h₁ := (extend R S).map_commSq (CommSq.mk (delta_hom P h n))
  have h₂ := CommSq.mk (boundary_natural (extend R S) (sequence_exact P h) n)
  have h₃ := CommSq.mk (HomologySequence.δ_naturality (sequenceHom S P T)
    (imageExact (extend R S) (sequence_exact P h))
    (sequence_exact (resolved S P) (extendExact S h)) (n+1) n (by simp))
  have h₄ := (CommSq.mk (delta_hom (resolved S P) (extendExact S h) n)).vert_inv
  exact (h₁.vert_comp (h₂.vert_comp (h₃.vert_comp h₄))).w

end SHIGURE.DerivedTensor.FlatChange
