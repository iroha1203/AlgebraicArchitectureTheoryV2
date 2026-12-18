import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalRepresentatives

/-! # A square-zero kernel in the actual sheaf of rings -/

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

/-- In (12.6) the product of two kernel sections is locally represented by an element
of the ideal square, hence vanishes on the original domain. -/
theorem square_zero (h : A.Local J) {z w : ((A.square J).quotient J).obj X}
    (hz : (A.projection J h).app X z = 0) (hw : (A.projection J h).app X w = 0) :
    z * w = 0 := by
  obtain ⟨S,hS,a⟩ := A.local_representatives J h z hz
  obtain ⟨T,hT,b⟩ := A.local_representatives J h w hw
  have hE := (A.square J).isSheaf J
  have hs := (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat)).mp hE
  have he := (isSheaf_iff_isSheaf_of_type J _).mp hs
  apply (he _ (J.intersection_covering hS hT)).isSeparatedFor.ext
  intro V f hf
  obtain ⟨x,hx,ex⟩ := a f hf.1
  obtain ⟨y,hy,ey⟩ := b f hf.2
  change ((A.square J).quotient J).map f.op (z*w) =
    ((A.square J).quotient J).map f.op 0
  rw [map_mul,map_zero,← ex,← ey,← map_mul]
  exact (A.square J).project_of_mem J (A.product_mem J hx hy)

end Ideals

end SHIGURE.Conormal
