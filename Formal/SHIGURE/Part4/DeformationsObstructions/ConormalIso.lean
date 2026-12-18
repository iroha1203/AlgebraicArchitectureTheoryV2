import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalBijective
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Limits

/-! # The sheaf quotient I modulo its square identifies the actual kernel -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)
variable (h : A.Local J)

/-- Sheafification of the additive quotient, as required by (12.6). -/
abbrev conormal := (presheafToSheaf J Ab).obj (A.normalPresheaf J)

/-- The additive kernel as an object of the category of sheaves. -/
def kernelSheaf (hA : A.Local J) : Sheaf J Ab.{max u v} :=
  ⟨A.coefficients J hA,(Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).mpr
    (A.coefficients_sheaf J hA)⟩

/-- Local representatives and equality modulo the square give the
canonical isomorphism between the sheaf quotient and the kernel. -/
def iso (hA : A.Local J) (hs : (A.square J).Local J) :
    A.conormal J ≅ A.kernelSheaf J hA := by
  have eqv : J.W (A.compare J hA) :=
    (J.W_iff_isLocallyBijective _).mpr
      ⟨Presheaf.isLocallyInjective_of_injective J _ (A.compare_injective J hA hs),
        A.compare_onto J hA⟩
  haveI := (J.W_iff _).mp eqv
  exact asIso ((presheafToSheaf J Ab).map (A.compare J hA)) ≪≫
    (sheafificationIso (A.kernelSheaf J hA)).symm

end Ideals

end SHIGURE.Conormal
