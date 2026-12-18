import Formal.SHIGURE.Part4.DeformationsObstructions.PatchTransport
import Mathlib.RingTheory.Kaehler.TensorProduct

/-! # Arbitrary change of the base algebra in Theorem 12.21(3)

## Implementation notes

Work with the pushout of the entire algebra. The intrinsic comparison
of differentials identifies the tensor product module without choosing
a new presentation or assuming that the ground ring map is flat.
-/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open Fitting
variable (B : Type u) (C : Type v) (A : Type w) (D : Type t)
  [CommRing B] [CommRing C] [CommRing A] [CommRing D]
  [Algebra B C] [Algebra B A] [Algebra B D] [Algebra A D] [Algebra C D]
  [IsScalarTower B A D] [IsScalarTower B C D] [Algebra.IsPushout B C A D]
  [fp : Module.FinitePresentation A (KaehlerDifferential B A)]
include B A fp

/-- Relative differentials are finitely presented after any base change. -/
theorem after :
    Module.FinitePresentation D (KaehlerDifferential C D) :=
  Module.FinitePresentation.of_equiv
    (KaehlerDifferential.tensorKaehlerEquiv B C A D)

/-- The intrinsic Fitting ideal of the new relative differentials
is extended from the original one, without a flatness condition. -/
theorem base_change (s : ℕ) :
    letI := after B C A D
    fittingIdeal D (KaehlerDifferential C D) s =
      Ideal.map (algebraMap A D) (fittingIdeal A (KaehlerDifferential B A) s) := by
  letI := after B C A D
  exact (transport (KaehlerDifferential.tensorKaehlerEquiv B C A D) s).trans
    (fittingIdeal_baseChange A D _ s)

end SHIGURE.SmoothPatch
