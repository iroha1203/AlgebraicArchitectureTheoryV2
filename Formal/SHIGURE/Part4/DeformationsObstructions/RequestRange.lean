import Formal.SHIGURE.Part4.DeformationsObstructions.RequestBlock

/-! # The internal derivative image in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial FirstOrder Jet
variable {k Z T J : Type u} [CommRing k]
  (F : J → MvPolynomial (Z ⊕ T) k) (t : T → k) (z : Z → k) (τ : T → k)
open Algebra Conormal

variable [Fintype Z] (h : Solves F t z)
include h

/-- The conormal differential in the chosen coordinates gives the
actual internal Jacobian, on every relation in the given list. -/
theorem evaluated (u : Z → k) :
    letI := (aeval (R := k) t).toAlgebra
    letI := (scalar F t z h).toAlgebra
    evaluate F (dual (presentation F).toExtension k (frame (presentation F) k u)) =
      internal F t z u := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (scalar F t z h).toAlgebra
  funext i
  rw [evaluate_apply,apply_frame]
  change _ = ∑ j, row (Sum.elim z t) (F i) (.inl j) * u j
  exact Finset.sum_congr rfl fun j _ => congrArg (· * u j) (entry F t z h i j)

/-- Evaluation identifies the full differential image with that of
the internal Jacobian. No regular sequence assumption is used. -/
theorem image :
    letI := (aeval (R := k) t).toAlgebra
    letI := (scalar F t z h).toAlgebra
    ∀ f : Dual F, evaluate F f ∈ LinearMap.range (internal F t z) ↔
      f ∈ LinearMap.range (dual (presentation F).toExtension k) := by
  letI := (aeval (R := k) t).toAlgebra
  letI := (scalar F t z h).toAlgebra
  intro f
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨frame (presentation F) k u,injective F ((evaluated F t z h u).trans hu)⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨u,rfl⟩ := (frame (presentation F) k).surjective g
    exact ⟨u,(evaluated F t z h u).symm⟩

end SHIGURE.Request
