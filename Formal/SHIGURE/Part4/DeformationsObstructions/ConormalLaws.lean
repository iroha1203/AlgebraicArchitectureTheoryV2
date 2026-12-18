import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalBundle
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalGenerated
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalZero

/-! # The short exact sequence of the primitive residuals in (12.6) -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Residuals
variable (r : Residuals O)
  (hO : Presheaf.IsSheaf J (O ⋙ forget CommRingCat))

/-- The two local membership conditions follow from the ambient sheaf condition. -/
theorem local_ideals (ho : Presheaf.IsSheaf J (O ⋙ forget CommRingCat)) :
    (r.generated J).Local J ∧ ((r.generated J).square J).Local J :=
  ⟨r.span.close_local J ho,(r.generated J).products.close_local J ho⟩

/-- The entire complex determined by the input residuals. -/
def extension (ho : Presheaf.IsSheaf J (O ⋙ forget CommRingCat)) :
    ShortComplex (Sheaf J Ab.{max u v}) :=
  (r.generated J).sequence J (r.local_ideals J ho).1 (r.local_ideals J ho).2

/-- Equation (12.6) is a short exact sequence of sheaves. -/
theorem short_exact : (r.extension J hO).ShortExact :=
  (r.generated J).short J (r.local_ideals J hO).1 (r.local_ideals J hO).2

/-- The actual ring projection associated to these residuals. -/
def pi (ho : Presheaf.IsSheaf J (O ⋙ forget CommRingCat)) :
    ((r.generated J).square J).quotient J ⟶ (r.generated J).quotient J :=
  (r.generated J).projection J (r.local_ideals J ho).1

/-- The final arrow in the additive sequence is the specified ring projection. -/
theorem last_eq : (r.extension J hO).g.val = additiveMap (r.pi J hO) := rfl

/-- Multiplication of two kernel sections vanishes. -/
theorem square_zero {x y : (((r.generated J).square J).quotient J).obj X}
    (hx : (r.pi J hO).app X x = 0) (hy : (r.pi J hO).app X y = 0) : x * y = 0 :=
  (r.generated J).square_zero J (r.local_ideals J hO).1 hx hy

end Residuals

end SHIGURE.Conormal
