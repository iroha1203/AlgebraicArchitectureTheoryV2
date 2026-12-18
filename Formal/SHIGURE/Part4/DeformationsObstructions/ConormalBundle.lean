import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalExact
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalShort

/-! # The additive sheaves of the two ring quotients -/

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

/-- The additive sheaf of the ring quotient. -/
def additiveQuotient : Sheaf J Ab.{max u v} :=
  ⟨additive (A.quotient J),(Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).mpr
    (additive_sheaf J _ (A.isSheaf J))⟩

/-- The map from the conormal sheaf in the category of additive sheaves. -/
def first (hA : A.Local J) (hS : (A.square J).Local J) :
    A.conormal J ⟶ (A.square J).additiveQuotient J := ⟨A.iota J hA hS⟩

/-- The map to the reduced ring as a morphism of additive sheaves. -/
def last (hA : A.Local J) :
    (A.square J).additiveQuotient J ⟶ A.additiveQuotient J :=
  ⟨additiveMap (A.projection J hA)⟩

variable (hs : (A.square J).Local J)

/-- The same local representatives prove local surjectivity of the additive map. -/
theorem last_onto : Presheaf.IsLocallySurjective J (A.last J h).val where
  imageSieve_mem {X} x := by
    haveI := A.projection_onto J h
    exact Presheaf.imageSieve_mem J (A.projection J h) x

/-- The short complex in (12.6) at a given ideal sheaf. -/
def sequence (hA : A.Local J) (hS : (A.square J).Local J) :
    ShortComplex (Sheaf J Ab.{max u v}) :=
  Sequence.complex (A.first J hA hS) (A.last J hA) (fun _ => A.image_iff J hA hS)

/-- The complex is short exact in the abelian category of sheaves. -/
theorem short : (A.sequence J h hs).ShortExact :=
  Sequence.short (A.first J h hs) (A.last J h) (A.iota_injective J h hs)
    (fun _ => A.image_iff J h hs) (A.last_onto J h)

end Ideals

end SHIGURE.Conormal
