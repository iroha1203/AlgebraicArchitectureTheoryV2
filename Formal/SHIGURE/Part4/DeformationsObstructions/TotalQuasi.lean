import Formal.SHIGURE.Part4.DeformationsObstructions.TotalPositive
import Formal.SHIGURE.Part4.DeformationsObstructions.TotalZero
import Mathlib.Algebra.Homology.QuasiIso

/-! # From exact augmented rows to the quasi-isomorphism in Section 12.4 -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Augmentation
variable {B : Grid.{w}} {K : CochainComplex Ab.{w} ℕ} (E : Augmentation B K)

/-- The actual comparison is a quasi-isomorphism with no bound on either
degree and no splitting assumed for the internal differential. -/
theorem quasi (H : E.Exact) : QuasiIso E.comparison := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_⟩
  cases i with
  | zero => exact E.zero_iso H
  | succ n => exact (Ariadne.Recovery.iso_iff (n+1) _).mpr ⟨E.injective H n,E.surjective H n⟩

end Augmentation

end SHIGURE.Totalization
