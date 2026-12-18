import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolKernel
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechResult
import Mathlib.AlgebraicGeometry.StructureSheaf

/-! # The structure sheaf and the two principal trivializing opens of (13.5) -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Opposite Alternating AlgebraicGeometry
namespace Sections

/-- Actual sections on the basic opens of the spectrum of the integers. -/
abbrev Gamma (d : ℤ) :=
  (Spec.structureSheaf ℤ).val.obj (op (PrimeSpectrum.basicOpen d))

/-- The group sheaf on the whole spectrum. -/
theorem group_gluing :
    Presheaf.IsSheaf (Opens.grothendieckTopology (PrimeSpectrum.Top ℤ))
      (groups (Spec.structureSheaf ℤ).val) :=
  kernel_sheaf _ (Spec.structureSheaf ℤ).2

/-- The solution sheaf on the whole spectrum. -/
theorem solution_gluing :
    Presheaf.IsSheaf (Opens.grothendieckTopology (PrimeSpectrum.Top ℤ))
      (sections (prescribed (Spec.structureSheaf ℤ).val)) :=
  isSheaf _ _ (Spec.structureSheaf ℤ).2

/-- Identify basic sections with the concrete localization in the fraction field. -/
def coordinates (d : ℤ) [NeZero d] : away d ≃ₐ[ℤ] Gamma d := by
  letI := localization d
  exact IsLocalization.algEquiv (Submonoid.powers d) _ _

/-- Restriction of sections is the same inclusion used in the Čech calculation. -/
theorem agrees {d e : ℤ} [NeZero d] [NeZero e] (h : d ∣ e)
    (i : PrimeSpectrum.basicOpen e ⟶ PrimeSpectrum.basicOpen d) :
    ((Spec.structureSheaf ℤ).val.map i.op).hom.comp (coordinates d).toRingEquiv.toRingHom =
      (coordinates e).toRingEquiv.toRingHom.comp (Alternating.cut h) := by
  letI := localization d
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  exact Subsingleton.elim _ _

end Sections

end SHIGURE.Protocol
